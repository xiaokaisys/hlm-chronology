/-
  年代学分析（litcheck chrono）：长篇小说里一切“过了几年”“某人几岁”“谁比谁大几岁”的说法，
  能否同时成立？不能时，最少要认定几条有误？哪几条是每一种最优方案都必须放弃的？
  在一切最优方案里，某人某时的年龄只能取哪些值？

  模型（年份层）
    · 顶点：每个时间锚点的年份 Y(t)，每个人物的出生年 B(p)。
    · ydiff  from→to [lo,hi]       ⟹  Y(to) − Y(from) ∈ [lo, hi]
    · age    p 在 t 时 [lo,hi] 岁    ⟹  Y(t) − B(p) ∈ [lo−1, hi−1]（虚岁）；elapsed 不减 1
    · agediff p 比 q 大 [lo,hi] 岁   ⟹  B(q) − B(p) ∈ [lo, hi]
  每条陈述是一组差分约束；矛盾 = 负环。

  两种度量
    T 叙事时序为硬：季节、叙述先后推出的年差（basis = season / order）当作硬约束，
      只问“数字（年龄、明说的年数）最少错几条”。
    A 全部为软：连季节推断也可以错。

  求解器（Bellman-Ford、蕴含命中集）不受信任；每个结论都附 Lean 证书（Theory/Chrono.lean）。
-/
import LitCheck.Model
import LitCheck.Kernel
import LitCheck.Report
import LitCheck.Theory.Chrono
open Lean

namespace LitCheck.ChronoFile

abbrev Edge := LitCheck.Theory.Chrono.Edge

structure Anchor where
  id : String
  ch : Nat
  desc : String := ""
  whenS : String := ""
  flash : Bool := false
  cite : Option Evidence := none
  deriving Inhabited

structure Person where
  id : String
  name : String
  deriving Inhabited

structure CStmt where
  id : String
  ch : Nat
  kind : String      -- ydiff / age / agediff
  basis : String     -- explicit / season / order
  voice : String
  gloss : String := ""
  cite : Option Evidence := none
  /-- a(y) − a(x) ∈ [lo, hi] -/
  x : Nat
  y : Nat
  lo : Option Int
  hi : Option Int
  /-- 原文的数字（岁数或年数），供显示 -/
  rlo : Option Int
  rhi : Option Int
  subj : String := ""
  deriving Inhabited

def CStmt.edges (s : CStmt) : List Edge :=
  (match s.hi with | some h => [(s.x, s.y, h)] | none => []) ++
  (match s.lo with | some l => [(s.y, s.x, -l)] | none => [])

structure Chron where
  anchors : Array Anchor
  persons : Array Person
  stmts : Array CStmt
  chapters : List Nat
  deriving Inhabited

def Chron.nv (c : Chron) : Nat := c.anchors.size + c.persons.size
def Chron.pv (c : Chron) (j : Nat) : Nat := c.anchors.size + j

def Chron.vname (c : Chron) (v : Nat) : String :=
  if v < c.anchors.size then s!"Y({c.anchors[v]!.id})"
  else s!"B({c.persons[v - c.anchors.size]!.name})"

def pad2 (n : Nat) : String := if n < 10 then s!"0{n}" else toString n

def rangeStr (lo hi : Option Int) : String :=
  match lo, hi with
  | some l, some h => if l == h then toString l else s!"{l}–{h}"
  | some l, none => s!"≥{l}"
  | none, some h => s!"≤{h}"
  | none, none => "任意"

/-! ## 解析 -/

def parseRange (j : Json) (k ctx : String) : Except String (Option Int × Option Int) := do
  match getField j k with
  | some (.arr a) =>
    if a.size != 2 then throw s!"{ctx}：{k} 应为 [下限, 上限]"
    let f : Json → Except String (Option Int) := fun x =>
      match x with
      | .null => pure none
      | _ => match x.getInt? with
        | .ok n => pure (some n)
        | .error _ => throw s!"{ctx}：{k} 的元素应为整数或 null"
    let lo ← f a[0]!
    let hi ← f a[1]!
    match lo, hi with
    | some l, some h => if l > h then throw s!"{ctx}：{k} 下限大于上限" else pure (lo, hi)
    | _, _ => pure (lo, hi)
  | _ => throw s!"{ctx}：缺少字段 {k}（[下限, 上限]）"

def parseRoster (j : Json) : Except String (Array Person) := do
  let ps ← arrField j "persons" "roster"
  let mut out : Array Person := #[]
  for p in ps do
    let id ← reqStr p "id" "roster"
    let name := (← optStr p "name" "roster").getD id
    if out.any (·.id == id) then throw s!"roster：id {id} 重复"
    out := out.push { id, name }
  return out

def parseChron (files : List (Nat × Json)) (roster : Array Person) : Except String Chron := do
  let mut anchors : Array Anchor := #[]
  let mut persons := roster
  let mut chapters : List Nat := []
  -- 非主要人物（x_ 开头）默认只在本回有效；links.json 的 global_persons 列出跨回的同一人物
  let mut glob : List String := []
  for (_, j) in files.filter (·.1 == 0) do
    glob := glob ++ (← strList j "global_persons" "links")
  let globF := glob
  let isScoped : String → Bool := fun id => id.startsWith "x_" && !globF.contains id
  for (ch, j) in files.filter (·.1 != 0) do
    let ctx := s!"第{ch}回"
    match getField j "chapter" with
    | some v =>
      match v.getNat? with
      | .ok n => if n != ch then throw s!"{ctx}：chapter 字段为 {n}，与文件名不符"
      | .error _ => throw s!"{ctx}：chapter 应为整数"
    | none => pure ()
    chapters := chapters ++ [ch]
    for a in ← arrField j "anchors" ctx do
      let id ← reqStr a "id" ctx
      let actx := s!"{ctx} 锚点 {id}"
      if anchors.any (·.id == id) then throw s!"{actx}：id 重复"
      if id.endsWith "_end" then throw s!"{actx}：_end 是保留的别名，不能用作 id"
      let desc := (← optStr a "desc" actx).getD ""
      let w := (← optStr a "when" actx).getD ""
      let flash ← match getField a "flash" with
        | some (.bool b) => pure b
        | none => pure false
        | _ => throw s!"{actx}：flash 应为 true/false"
      let cite ← optEvidence a "cite" actx
      anchors := anchors.push { id, ch, desc, whenS := w, flash, cite }
    for p in ← arrField j "persons" ctx do
      let id ← reqStr p "id" ctx
      let name := (← optStr p "name" ctx).getD id
      let sid := if isScoped id then s!"{id}@{pad2 ch}" else id
      let sname := if isScoped id then s!"{name}（{ch}回）" else name
      if !persons.any (·.id == sid) then persons := persons.push { id := sid, name := sname }
  -- 占位锚点：引用了不在本组标注里的 tNN_end（分段标注时上一回在别人手里）
  for (_, j) in files do
    for s in ← arrField j "statements" "statements" do
      for k in ["from", "to", "at"] do
        match getField s k with
        | some (.str r) =>
          if r.startsWith "t" && r.endsWith "_end" then
            match ((r.drop 1).dropRight 4).toString.toNat? with
            | some n =>
              if !chapters.contains n && !anchors.any (·.id == s!"t{pad2 n}_end") then
                anchors := anchors.push { id := s!"t{pad2 n}_end", ch := n, desc := "（占位：上一回的结尾，不在本组标注里）" }
            | none => pure ()
        | _ => pure ()
  -- 别名 tNN_end：该回最后一个主线锚点
  let mut alias : List (String × Nat) := []
  for i in [0:anchors.size] do
    if !chapters.contains anchors[i]!.ch then
      alias := alias ++ [(s!"t{anchors[i]!.ch}_end", i)]
  for ch in chapters do
    let idx := (List.range anchors.size).filter fun i => anchors[i]!.ch == ch && !anchors[i]!.flash
    match idx.getLast? with
    | some i => alias := alias ++ [(s!"t{pad2 ch}_end", i), (s!"t{ch}_end", i)]
    | none => pure ()
  let anchorsF := anchors
  let aliasF := alias
  let resolveA : String → String → Except String Nat := fun ref ctx =>
    match anchorsF.findIdx? (·.id == ref) with
    | some i => pure i
    | none => match aliasF.lookup ref with
      | some i => pure i
      | none => throw s!"{ctx}：未定义的锚点 {ref}"
  let personsF := persons
  -- 人物别名（links.json 的 aliases）：同一人物在不同段落里用了不同的 x_ id
  let mut palias : List (String × String) := []
  for (_, j) in files.filter (·.1 == 0) do
    for al in ← arrField j "aliases" "aliases" do
      let a ← reqStr al "id" "aliases"
      let b ← reqStr al "same_as" "aliases"
      if !personsF.any (·.id == b) then throw s!"aliases：same_as {b} 不是已声明的人物"
      palias := palias ++ [(a, b)]
  let paliasF := palias
  -- 本回没声明、但同一标注段（每 8 回一段）里更早的回声明过的 x_ 人物，沿用那一次声明
  let scopeRef : String → Nat → String := fun r ch =>
    if !isScoped r then r else
    let here := s!"{r}@{pad2 ch}"
    if personsF.any (·.id == here) then here else
    let earlier := (List.range ch).reverse.find? fun c =>
      c ≥ 1 && (c - 1) / 8 == (ch - 1) / 8 && personsF.any (·.id == s!"{r}@{pad2 c}")
    match earlier with
    | some c => s!"{r}@{pad2 c}"
    | none => here
  let resolveP : String → Nat → String → Except String Nat := fun ref0 ch ctx =>
    let r1 := scopeRef ref0 ch
    let ref := (paliasF.lookup r1).getD ((paliasF.lookup ref0).getD r1)
    match personsF.findIdx? (·.id == ref) with
    | some j => pure (anchorsF.size + j)
    | none => throw s!"{ctx}：未定义的人物 {ref}（主要人物用 roster 的 id，其他人物先在 persons 里声明）"
  let pname : Nat → String := fun v => personsF[v - anchorsF.size]!.name
  let mut stmts : Array CStmt := #[]
  for (ch, j) in files do
    let ctx := s!"第{ch}回"
    for s in ← arrField j "statements" ctx do
      let id ← reqStr s "id" ctx
      let sctx := s!"{ctx} 陈述 {id}"
      if stmts.any (·.id == id) then throw s!"{sctx}：id 重复"
      let ty ← oneOf (← reqStr s "type" sctx) ["ydiff", "age", "agediff"] "type" sctx
      let basis ← oneOf ((← optStr s "basis" sctx).getD "explicit") ["explicit", "season", "order", "identity"] "basis" sctx
      let voice := (← optStr s "voice" sctx).getD "narrator"
      if voice != "narrator" && !personsF.any (fun p => p.id == voice || p.id.startsWith (voice ++ "@")) then
        throw s!"{sctx}：voice {voice} 既不是 narrator 也不是已声明的人物"
      let gloss := (← optStr s "gloss" sctx).getD ""
      let cite ← optEvidence s "cite" sctx
      if ty == "ydiff" then
        let fr ← reqStr s "from" sctx
        let to ← reqStr s "to" sctx
        let (lo, hi) ← parseRange s "years" sctx
        let x ← resolveA fr sctx
        let y ← resolveA to sctx
        if basis == "order" && (lo != some 0 || hi != none) then
          throw s!"{sctx}：basis 为 order 时 years 只能是 [0, null]"
        if basis == "identity" && (lo != some 0 || hi != some 0) then
          throw s!"{sctx}：basis 为 identity（同一事件）时 years 只能是 [0, 0]"
        let ch := if ch == 0 then anchorsF[y]!.ch else ch
        stmts := stmts.push { id := id, ch := ch, kind := ty, basis := basis, voice := voice, gloss := gloss, cite := cite, x := x, y := y, lo := lo, hi := hi, rlo := lo, rhi := hi, subj := s!"{anchorsF[x]!.id}→{anchorsF[y]!.id}" }
      else if ty == "age" then
        let p ← resolveP (← reqStr s "person" sctx) ch sctx
        let t ← resolveA (← reqStr s "at" sctx) sctx
        let (lo, hi) ← parseRange s "age" sctx
        let unit ← oneOf ((← optStr s "unit" sctx).getD "sui") ["sui", "elapsed"] "unit" sctx
        let sh : Int := if unit == "sui" then 1 else 0
        let subj := s!"{pname p}@{anchorsF[t]!.id}{if unit == "elapsed" then "（满年）" else ""}"
        let lo' := lo.map (· - sh)
        let hi' := hi.map (· - sh)
        stmts := stmts.push { id := id, ch := ch, kind := ty, basis := basis, voice := voice, gloss := gloss, cite := cite, x := p, y := t, lo := lo', hi := hi', rlo := lo, rhi := hi, subj := subj }
      else
        let p ← resolveP (← reqStr s "older" sctx) ch sctx
        let q ← resolveP (← reqStr s "younger" sctx) ch sctx
        let (lo, hi) ← parseRange s "years" sctx
        stmts := stmts.push { id := id, ch := ch, kind := ty, basis := basis, voice := voice, gloss := gloss, cite := cite, x := p, y := q, lo := lo, hi := hi, rlo := lo, rhi := hi, subj := s!"{pname p}比{pname q}大" }
  return { anchors := anchorsF, persons := personsF, stmts, chapters }

def CStmt.claim (s : CStmt) : String :=
  match s.kind with
  | "ydiff" => s!"{s.subj} 相隔 {rangeStr s.rlo s.rhi} 年"
  | "age" => s!"{s.subj} {rangeStr s.rlo s.rhi} 岁"
  | _ => s!"{s.subj} {rangeStr s.rlo s.rhi} 岁"

def basisName : String → String
  | "explicit" => "明言" | "season" => "季节/紧接推断" | "order" => "叙述先后" | "identity" => "同一事件" | b => b

def Chron.voiceName (c : Chron) (v : String) : String :=
  if v == "narrator" then "叙述者" else
  match c.persons.find? (·.id == v) with
  | some p => p.name
  | none => v

def Chron.line (c : Chron) (i : Nat) : String :=
  let s := c.stmts[i]!
  let q := match s.cite with
    | some e => s!" 第{s.ch}回¶{e.para}「{e.quote}」"
    | none => s!" 第{s.ch}回"
  s!"{s.id} {s.claim}（{basisName s.basis}，{c.voiceName s.voice}）{q}"

/-! ## 格式检查（给标注者的唯一反馈） -/

def recallKeys : List String := ["歲", "載", "年紀", "生日", "生辰", "去年", "前年", "明年", "次年", "後年"]

def lintChron (c : Chron) (texts : List (Nat × Array String)) : List Violation := Id.run do
  let mut out : List Violation := []
  let paraOf := fun (ch : Nat) => (texts.lookup ch).getD #[]
  for a in c.anchors do
    match a.cite with
    | some e => out := out ++ checkCite (paraOf a.ch) s!"第{a.ch}回 锚点 {a.id}" e
    | none => pure ()
  for s in c.stmts do
    match s.cite with
    | some e => out := out ++ checkCite (paraOf s.ch) s!"第{s.ch}回 陈述 {s.id}" e
    | none => out := out ++ [mkErr "C1.nocite" s!"第{s.ch}回 陈述 {s.id}：缺少引文"]
  -- 每回第一个主线锚点要从上一回接过来
  let chs := c.chapters
  match chs.min? with
  | none => pure ()
  | some m =>
    for ch in chs do
      if ch != m && chs.contains (ch - 1) then
        let linked := c.stmts.any fun s =>
          s.kind == "ydiff" && s.x < c.anchors.size && s.y < c.anchors.size &&
          ((c.anchors[s.x]!.ch == ch - 1 && c.anchors[s.y]!.ch == ch) ||
           (c.anchors[s.y]!.ch == ch - 1 && c.anchors[s.x]!.ch == ch))
        if !linked then
          out := out ++ [mkErr "C2.link" s!"第{ch}回：没有一条 ydiff 把本回接到第{ch - 1}回"]
  -- 回内主线锚点要用 ydiff 接到另一个主线锚点
  for ch in chs do
    let mains := (List.range c.anchors.size).filter fun i => c.anchors[i]!.ch == ch && !c.anchors[i]!.flash
    if mains.isEmpty then
      out := out ++ [mkErr "C5.nomain" s!"第{ch}回：没有主线锚点（flash 为 false 的锚点）"]
    for i in mains.drop 1 do
      let ok := c.stmts.any fun s =>
        s.kind == "ydiff" && (s.x == i || s.y == i) &&
        (let o := if s.x == i then s.y else s.x
         o < c.anchors.size && o != i && !c.anchors[o]!.flash)
      if !ok then
        out := out ++ [mkErr "C5.chain" s!"第{ch}回 锚点 {c.anchors[i]!.id}：没有 ydiff 把它接到另一个主线锚点"]
  -- 孤立锚点
  for i in [0:c.anchors.size] do
    if !c.stmts.any (fun s => s.x == i || s.y == i) then
      out := out ++ [mkWarn "C3.isolated" s!"锚点 {c.anchors[i]!.id} 没有任何陈述用到"]
  -- 召回提示：含年龄/年数字样、却没有陈述引用的段落
  for (ch, ps) in texts do
    if c.chapters.contains ch then
      for p in [0:ps.size] do
        let hit := recallKeys.filter fun k => (ps[p]!.splitOn k).length > 1
        if !hit.isEmpty then
          let cited := c.stmts.any fun s => s.ch == ch && (s.cite.map (·.para)) == some (p + 1)
          if !cited then
            out := out ++ [mkWarn "C4.recall" s!"第{ch}回第{p + 1}段含「{"、".intercalate hit}」，没有陈述引用；请确认其中没有年龄或年数的说法"]
  return out

/-! ## 差分约束问题 -/

structure DProb where
  nv : Nat
  hard : Array Edge
  soft : Array (List Edge)
  deriving Inhabited

abbrev TEdge := Edge × Option Nat

/-- 前驱图里的环：返回环上一点。 -/
def predCycle (n : Nat) (es2 : Array TEdge) (pred : Array Nat) : Option Nat := Id.run do
  let none_ := es2.size
  let mut st : Array Nat := Array.replicate n 0
  for v in [0:n] do
    if st[v]! == 0 && pred[v]! < none_ then
      let mut x := v
      let mut go := true
      let mut found : Option Nat := none
      for _ in [0:n + 1] do
        if go then
          if st[x]! == 0 then
            st := st.set! x (v + 1)
            let k := pred[x]!
            if k < none_ then x := es2[k]!.1.1 else go := false
          else
            if st[x]! == v + 1 then found := some x
            go := false
      if found.isSome then return found
  return none

/-- Bellman-Ford（虚拟源，原地松弛，正反两向排序）。可行 ⟹ 势函数；不可行 ⟹ 一个负环（按走向排列）。 -/
def DProb.check (p : DProb) (keep : Nat → Bool) : Except (List TEdge) (Array Int) := Id.run do
  let mut es : Array TEdge := p.hard.map fun e => (e, none)
  for i in [0:p.soft.size] do
    if keep i then
      for e in p.soft[i]! do es := es.push (e, some i)
  let fwd := (es.filter fun (e, _) => e.1 ≤ e.2.1).qsort (fun a b => a.1.1 < b.1.1)
  let bwd := (es.filter fun (e, _) => e.1 > e.2.1).qsort (fun a b => a.1.1 > b.1.1)
  let es2 := fwd ++ bwd
  let n := p.nv
  let none_ := es2.size
  -- 只数用到的顶点：轮数上界 = 活跃顶点数 + 1
  let mut act : Array Bool := Array.replicate n false
  for (e, _) in es2 do act := (act.set! e.1 true).set! e.2.1 true
  let na := (act.toList.filter id).length
  let mut dist : Array Int := Array.replicate n 0
  let mut pred : Array Nat := Array.replicate n none_
  let mut last : Option Nat := none
  let mut done := false
  let mut cycAt : Option Nat := none
  for pass in [0:na + 2] do
    if !done && cycAt.isNone then
      let mut changed : Option Nat := none
      for k in [0:es2.size] do
        let ((u, v, w), _) := es2[k]!
        if dist[u]! + w < dist[v]! then
          dist := dist.set! v (dist[u]! + w)
          pred := pred.set! v k
          changed := some v
      match changed with
      | none => done := true
      | some v =>
        last := some v
        -- 每隔几轮查一次前驱图：前驱图里的环必是负环
        if pass % 4 == 3 || pass ≥ na then cycAt := predCycle n es2 pred
  if done then return .ok dist
  let start : Option Nat := match cycAt with
    | some x => some x
    | none => last
  match start with
  | none => return .ok dist
  | some v0 =>
    let mut x := v0
    if cycAt.isNone then
      for _ in [0:n] do
        let k := pred[x]!
        if k < none_ then x := es2[k]!.1.1
    let mut cyc : List TEdge := []
    let mut y := x
    let mut fin := false
    for _ in [0:n + 1] do
      if !fin then
        let k := pred[y]!
        if k < none_ then
          cyc := es2[k]! :: cyc
          y := es2[k]!.1.1
          if y == x then fin := true
        else fin := true
    return .error cyc

def DProb.feasible (p : DProb) (keep : Nat → Bool) : Bool :=
  match p.check keep with
  | .ok _ => true
  | .error _ => false

def cycleStmts (cyc : List TEdge) : List Nat := (cyc.filterMap (·.2)).eraseDups

def DProb.minimizeCore (p : DProb) (c : List Nat) : List Nat :=
  c.foldl (fun cur s =>
    let trial := cur.erase s
    if p.feasible (fun i => trial.contains i) then cur else trial) c

/-! ### 精确命中集（分量分解 + 分支定界） -/

def greedyDisjoint (cs : List (List Nat)) : Nat :=
  let sorted := cs.mergeSort (fun a b => a.length ≤ b.length)
  (sorted.foldl (fun (acc : List (List Nat)) c =>
    if acc.all (fun d => c.all fun x => !d.contains x) then c :: acc else acc) []).length

/-- 分支定界，带节点预算：(结果, 剩余预算)。预算耗尽时结果为 none 且剩余为 0。 -/
partial def hsSearchF (f : Nat) (H : List Nat) (cs : List (List Nat)) (fuel : Nat) : Option (List Nat) × Nat :=
  if fuel == 0 then (none, 0) else
  let unhit := cs.filter fun c => !c.any H.contains
  match unhit with
  | [] => (some H, fuel)
  | c0 :: rest =>
    if f == 0 || greedyDisjoint unhit > f then (none, fuel - 1)
    else
      let c := rest.foldl (fun b c => if c.length < b.length then c else b) c0
      let rec go (xs : List Nat) (fu : Nat) : Option (List Nat) × Nat :=
        match xs with
        | [] => (none, fu)
        | x :: xs' =>
          let (r, fu') := hsSearchF (f - 1) (x :: H) unhit fu
          match r with
          | some h => (some h, fu')
          | none => if fu' == 0 then (none, 0) else go xs' fu'
      go c (fuel - 1)

def components (cs : List (List Nat)) : List (List (List Nat)) :=
  cs.foldl (fun comps c =>
    let (touch, rest) := comps.partition fun comp => comp.any fun d => d.any c.contains
    (c :: touch.flatten) :: rest) []

/-- 贪心命中集：每次取命中未命中核最多的元素。 -/
partial def greedyHit (cs : List (List Nat)) : List Nat :=
  let rec go (H : List Nat) : List Nat :=
    let unhit := cs.filter fun c => !c.any H.contains
    if unhit.isEmpty then H else
    let U := unhit.flatten.eraseDups
    let best := U.foldl (fun (b : Nat × Nat) x =>
      let n := (unhit.filter (·.contains x)).length
      if n > b.2 then (x, n) else b) (U.head!, 0)
    go (best.1 :: H)
  go []

def hsBudget : Nat := 200000

/-- 命中集化简（最小命中数不变，化简后问题的解也是原问题的解）：
    去掉真包含别的核的核；去掉被支配的元素（它所在的核都含另一元素 y；集合相同时留编号小的）。 -/
partial def hsReduce (cs : List (List Nat)) : List (List Nat) :=
  let cs1 := (cs.map (·.eraseDups)).eraseDups
  let cs2 := cs1.filter fun c => !cs1.any fun d => d.length < c.length && d.all c.contains
  let U := cs2.flatten.eraseDups
  let csA := cs2.toArray
  let occs : List (Nat × List Nat) := U.map fun x => (x, (List.range csA.size).filter fun i => csA[i]!.contains x)
  let drop := occs.filterMap fun (x, ox) =>
    if occs.any (fun (y, oy) => y != x && ox.all oy.contains && (ox.length < oy.length || y < x)) then some x else none
  if drop.isEmpty && cs2.length == cs1.length then cs2
  else hsReduce (cs2.map fun c => c.filter (!drop.contains ·))

/-- 分支定界（化简之后的一个分量）。 -/
def hsCompE0 (comp : List (List Nat)) : List Nat × Bool := Id.run do
  let lb := greedyDisjoint comp
  let ub := greedyHit comp
  let mut fuel := hsBudget
  for f in [lb:ub.length] do
    let (r, fu) := hsSearchF f [] comp fuel
    match r with
    | some h => return (h, true)
    | none =>
      if fu == 0 then return (ub, false)
      fuel := fu
  return (ub, true)

/-- 一个分量的最小命中集；第二项为真表示已证明最小（在预算内搜完）。 -/
def hsCompE (comp : List (List Nat)) : List Nat × Bool :=
  let rs := (components (hsReduce comp)).map hsCompE0
  (rs.flatMap (·.1), rs.all (·.2))

def hsComp (comp : List (List Nat)) : List Nat := (hsCompE comp).1

def hsExactE (cs : List (List Nat)) : List Nat × Bool :=
  let rs := (components cs.eraseDups).map hsCompE
  ((rs.flatMap (·.1)).mergeSort (· ≤ ·), rs.all (·.2))

def hsExact (cs : List (List Nat)) : List Nat := (hsExactE cs).1

/-! ### 蕴含命中集 MaxSAT -/

structure Found where
  H : List Nat
  pot : Array Int
  cores : List (List Nat)
  exact : Bool := true
  deriving Inhabited

/-- 不可行时，从负环出发，连续抽出若干互不相交的极小核。 -/
partial def DProb.batch (p : DProb) (drop : List Nat) (acc : List (List Nat)) (cyc : List TEdge)
    (g : Nat) : List (List Nat) :=
  let c := p.minimizeCore (cycleStmts cyc)
  let acc := c :: acc
  if c.isEmpty || g == 0 then acc else
  let drop := drop ++ c
  match p.check (fun i => !drop.contains i) with
  | .ok _ => acc
  | .error cyc' => p.batch drop acc cyc' (g - 1)

partial def DProb.ihs (p : DProb) (cores : List (List Nat)) (fuel : Nat) : Option Found :=
  let (H, ex) := hsExactE cores
  match p.check (fun i => !H.contains i) with
  | .ok pot => some { H, pot, cores, exact := ex }
  | .error cyc =>
    if fuel == 0 then none else
    let new := p.batch H [] cyc 64
    if new.any (·.isEmpty) then none else p.ihs (new ++ cores) (fuel - 1)

/-! ### 下界证书 -/

/-- 分支树（与 Theory.Chrono.BTree 同构）。 -/
inductive ETree where
  | lp (w : List (Nat × Nat))
  | split (x : Nat) (yes no : ETree)
  deriving Inhabited

def ETree.leaves : ETree → Nat
  | .lp _ => 1
  | .split _ y n => y.leaves + n.leaves

/-- 一个下界块的内容：块里的核、本块下界 k，以及核对方式所需的数据（见 Theory.Chrono.MBlock）。 -/
structure Fam where
  cores : List (List Nat)
  k : Nat
  w : List Nat := []
  D : Nat := 1
  bt : Option ETree := none
  deriving Inhabited

structure CBlock where
  U : List Nat
  ids : List Nat
  f : Fam
  deriving Inhabited

structure LBCert where
  cores : List (List Nat)
  blocks : List CBlock
  /-- 硬约束本身矛盾时为真：证书用空核 -/
  hardBad : Bool := false
  deriving Inhabited

def LBCert.total (c : LBCert) : Nat := (c.blocks.map (·.f.k)).sum

/-- 与内核里 canHit 完全同序的搜索，数节点（超过 cap 即停）。 -/
partial def canHitNodes (cap : Nat) : Nat → List Nat → List (List Nat) → Nat → Bool × Nat
  | 0, H, cs, n => (cs.all (fun c => c.any (fun x => H.contains x)), n + 1)
  | f + 1, H, cs, n =>
    if n > cap then (true, n) else
    match cs.find? (fun c => !c.any (fun x => H.contains x)) with
    | none => (true, n + 1)
    | some c =>
      c.foldl (fun (acc : Bool × Nat) x =>
        if acc.1 || acc.2 > cap then acc else canHitNodes cap f (x :: H) cs acc.2) (false, n + 1)

def kernelNodeCap : Nat := 3000

/-- 内核核对 canHit (k−1) [] comp 要走的节点数；none = 超过上限。 -/
def kernelCost (comp : List (List Nat)) (k : Nat) : Option Nat :=
  if k == 0 then some 0 else
  let (_, n) := canHitNodes kernelNodeCap (k - 1) [] comp 0
  if n > kernelNodeCap then none else some n

/-- 最大的一族两两不相交的核（贪心，短核优先）。 -/
def disjointFamily (cs : List (List Nat)) : List (List Nat) :=
  let sorted := cs.mergeSort (fun a b => a.length ≤ b.length)
  (sorted.foldl (fun (acc : List (List Nat)) c =>
    if acc.all (fun d => c.all fun x => !d.contains x) then acc ++ [c] else acc) [])

/-- 一次单纯形求解（扁平 FloatArray 表，原地转轴）。bland = true 用 Bland 规则（防循环），否则用 Dantzig 规则。
    返回 (y, 是否在迭代上限内收敛)。 -/
def packLPRun (cs : Array (List Nat)) (U : Array Nat) (bland : Bool) : Array Float × Bool := Id.run do
  let m := cs.size
  let n := U.size
  let cols := m + n
  let W := cols + 1
  -- 元素 → 行号
  let mx := U.foldl max 0
  let mut rowOf : Array Nat := Array.replicate (mx + 1) n
  for r in [0:n] do rowOf := rowOf.set! U[r]! r
  let mut T : FloatArray := FloatArray.mk (Array.replicate (n * W) 0.0)
  for j in [0:m] do
    for x in cs[j]! do
      if x ≤ mx then
        let r := rowOf[x]!
        if r < n then T := T.set! (r * W + j) 1.0
  for r in [0:n] do
    T := T.set! (r * W + m + r) 1.0
    T := T.set! (r * W + cols) 1.0
  let mut z : FloatArray := FloatArray.mk (Array.replicate W 0.0)
  for j in [0:m] do z := z.set! j (-1.0)
  let mut basis : Array Nat := (Array.range n).map (m + ·)
  let maxIt := 4 * (m + n) + 50
  let mut conv := false
  for _ in [0:maxIt] do
    -- 入基列
    let mut ent : Option Nat := none
    let mut ev : Float := -1e-9
    for j in [0:cols] do
      let zj := z.get! j
      if bland then
        if ent.isNone && zj < -1e-9 then ent := some j
      else if zj < ev then
        ent := some j
        ev := zj
    match ent with
    | none =>
      conv := true
      break
    | some e =>
      -- 出基行：最小比值，平局取基变量编号小者
      let mut best : Option Nat := none
      let mut bv : Float := 0.0
      for r in [0:n] do
        let a := T.get! (r * W + e)
        if a > 1e-9 then
          let ratio := T.get! (r * W + cols) / a
          match best with
          | none =>
            best := some r
            bv := ratio
          | some br =>
            if ratio < bv - 1e-12 || (ratio < bv + 1e-12 && basis[r]! < basis[br]!) then
              best := some r
              bv := ratio
      match best with
      | none =>
        conv := true
        break
      | some r =>
        let piv := T.get! (r * W + e)
        let base := r * W
        for j in [0:W] do T := T.set! (base + j) (T.get! (base + j) / piv)
        for r2 in [0:n] do
          if r2 != r then
            let b2 := r2 * W
            let fct := T.get! (b2 + e)
            if fct != 0.0 then
              for j in [0:W] do
                let pj := T.get! (base + j)
                if pj != 0.0 then T := T.set! (b2 + j) (T.get! (b2 + j) - fct * pj)
        let fz := z.get! e
        if fz != 0.0 then
          for j in [0:W] do
            let pj := T.get! (base + j)
            if pj != 0.0 then z := z.set! j (z.get! j - fz * pj)
        basis := basis.set! r e
  let mut y := Array.replicate m 0.0
  for r in [0:n] do
    if basis[r]! < m then y := y.set! basis[r]! (T.get! (r * W + cols))
  return (y, conv)

/-- 装箱线性规划：max Σ y_c，s.t. 每个元素 x：Σ_{c∋x} y_c ≤ 1，y ≥ 0。
    先用 Dantzig 规则，未收敛再用 Bland 规则。浮点只用来找权重，证书里的整数权重由内核重新核对。 -/
def packLP (cs : Array (List Nat)) (U : Array Nat) : Array Float :=
  let (y, ok) := packLPRun cs U false
  if ok then y else (packLPRun cs U true).1
def packD : Nat := 720720

/-- 分数装箱下界：(用到的核, 整数权重, 分母, 下界 k)。整数化后逐行修正，保证每行负载 ≤ D。 -/
def packCert (comp : List (List Nat)) : List (List Nat) × List Nat × Nat × Nat := Id.run do
  let cs := comp.toArray
  let U := (comp.flatten.eraseDups).toArray
  if cs.isEmpty then return ([], [], packD, 0)
  let y := packLP cs U
  let D := packD
  let mut w : Array Nat := y.map fun v => if v ≤ 0.0 then 0 else (v * D.toFloat).floor.toUInt64.toNat
  for x in U do
    let rowIdx := (List.range cs.size).filter fun j => cs[j]!.contains x
    let mut ld := (rowIdx.map fun j => w[j]!).sum
    for j in rowIdx do
      if ld > D then
        let cut := min (ld - D) w[j]!
        w := w.set! j (w[j]! - cut)
        ld := ld - cut
  let sel := (List.range cs.size).filter fun j => w[j]! > 0
  let tot := (sel.map fun j => w[j]!).sum
  let k := if tot == 0 then 0 else (tot + D - 1) / D
  return (sel.map (cs[·]!), sel.map (w[·]!), D, k)

/-- 与 cs 逐个对齐的装箱权重及其下界（分母 packD）。 -/
def packFull (cs : List (List Nat)) : List Nat × Nat := Id.run do
  let csA := cs.toArray
  if csA.isEmpty then return ([], 0)
  let U := (cs.flatten.eraseDups).toArray
  let y := packLP csA U
  let D := packD
  let mut w : Array Nat := y.map fun v => if v ≤ 0.0 then 0 else (v * D.toFloat).floor.toUInt64.toNat
  for x in U do
    let rowIdx := (List.range csA.size).filter fun j => csA[j]!.contains x
    let mut ld := (rowIdx.map fun j => w[j]!).sum
    for j in rowIdx do
      if ld > D then
        let cut := min (ld - D) w[j]!
        w := w.set! j (w[j]! - cut)
        ld := ld - cut
  let tot := w.toList.sum
  return (w.toList, if tot == 0 then 0 else (tot + D - 1) / D)

/-- 一个子族的最好单块：装箱块，或互不相交的单核块。 -/
def bestSingleBlock (comp : List (List Nat)) : List Fam :=
  let fam := disjointFamily comp
  let (lpC, lpW, lpD, kLP) := packCert comp
  if kLP > fam.length then [{ cores := lpC, k := kLP, w := lpW, D := lpD }]
  else fam.map fun c => { cores := [c], k := 1 }

def blocksTotal (bs : List Fam) : Nat := (bs.map (·.k)).sum

/-- 拆块：丢掉含某个元素（或某两个元素）的全部核，剩下的分成并集互不相交的子族，各自取装箱下界。 -/
def splitBlocks (comp : List (List Nat)) (target : Nat) : Option (List Fam) := Id.run do
  let U := comp.flatten.eraseDups
  let freq := fun x => (comp.filter (·.contains x)).length
  let order := (U.mergeSort (fun a b => freq a ≥ freq b)).take 40
  let eval := fun (drop : List Nat) =>
    let rest := comp.filter fun c => !c.any drop.contains
    (components rest).flatMap bestSingleBlock
  let mut best : Option (List Fam) := none
  let mut bestV := 0
  for x in order do
    let bs := eval [x]
    if blocksTotal bs ≥ target then return some bs
    if blocksTotal bs > bestV then
      best := some bs
      bestV := blocksTotal bs
  for i in [0:order.length] do
    for j in [i + 1:order.length] do
      let bs := eval [order[i]!, order[j]!]
      if blocksTotal bs ≥ target then return some bs
      if blocksTotal bs > bestV then
        best := some bs
        bestV := blocksTotal bs
  return best

def lpVal (cs : List (List Nat)) : Float :=
  if cs.isEmpty then 0.0 else
  ((packLP cs.toArray (cs.flatten.eraseDups).toArray).foldl (· + ·) 0.0)

/-- 分支定界证书：装箱已够 ⟹ 叶子；否则选一个元素 x 二分：x 在命中集（去掉含 x 的核，还要 k−1），
    或 x 不在（把 x 从各核删去，还要 k）。x 用强分支挑选：两支线性规划值中较小者最大。
    返回 (树, 剩余节点预算)。 -/
partial def splitSearch (cs : List (List Nat)) (k fuel : Nat) : Option ETree × Nat := Id.run do
  if k == 0 then return (some (.lp []), fuel)
  match cs.idxOf? [] with
  | some i => return (some (.lp [(i, packD * k)]), fuel)
  | none => pure ()
  let (w, kx) := packFull cs
  if kx ≥ k then return (some (.lp ((List.range w.length).zip w |>.filter (·.2 > 0))), fuel)
  if fuel == 0 then return (none, 0)
  let U := cs.flatten.eraseDups
  let freq := fun x => (cs.filter (·.contains x)).length
  let cands := (U.mergeSort (fun a b => freq a ≥ freq b)).take 8
  let mut best := cands.headD 0
  let mut bestS : Float := -1.0
  for x in cands do
    let ys := cs.filter (fun c => !c.contains x)
    let ns := cs.map (fun c => c.filter (· != x))
    let vy := lpVal ys + 1.0
    let vn := if ns.any (·.isEmpty) then 1.0e9 else lpVal ns
    let sc := if vy < vn then vy else vn
    if sc > bestS then
      best := x
      bestS := sc
  let x := best
  let (ty, f1) := splitSearch (cs.filter (fun c => !c.contains x)) (k - 1) (fuel - 1)
  match ty with
  | none => return (none, f1)
  | some ty =>
    let (tn, f2) := splitSearch (cs.map (fun c => c.filter (· != x))) k f1
    match tn with
    | none => return (none, f2)
    | some tn => return (some (.split x ty tn), f2)

def splitFuel : Nat := 3000

/-- 分支定界块。 -/
def branchCert (comp : List (List Nat)) (target : Nat) : Option Fam :=
  match (splitSearch comp target splitFuel).1 with
  | some t => some { cores := comp, k := target, D := packD, bt := some t }
  | none => none

/-- 块下界证书。每个分量依次尝试：
    1. 互不相交的核已够；2. 分数装箱（线性规划对偶）已够；3. canHit 穷举代价小；
    4. 在一个核上分支、各支用装箱；5. 拆块；6. 否则取能得到的最好下界。 -/
def lbCert (known : List (List Nat)) : LBCert := Id.run do
  let known := known.eraseDups
  let comps := components known
  let mut fams : List Fam := []
  for comp in comps do
    let (h, ex) := hsCompE comp
    let hN := h.length
    let fam := disjointFamily comp
    if fam.length ≥ hN then
      fams := fams ++ fam.map fun c => { cores := [c], k := 1 }
    else
      let (lpC, lpW, lpD, kLP) := packCert comp
      if kLP ≥ hN then
        fams := fams ++ [{ cores := lpC, k := kLP, w := lpW, D := lpD }]
      else
        -- 先试小的分支定界树：叶子是线性检查，内核核对远比 canHit 穷举便宜
        let small : Option ETree := match (splitSearch comp hN 300).1 with
          | some t => if t.leaves ≤ 64 then some t else none
          | none => none
        match small with
        | some t => fams := fams ++ [{ cores := comp, k := hN, D := packD, bt := some t }]
        | none =>
        let hit : Option (List (List Nat)) := if !ex then none else
          let byLong := comp.mergeSort (fun a b => a.length ≥ b.length)
          let pr0 := byLong.foldl (fun keep c =>
            let rest := keep.erase c
            let (h', ex') := hsCompE rest
            if ex' && h'.length == hN then rest else keep) byLong
          let pr := pr0.mergeSort (fun a b => a.length ≤ b.length)
          (kernelCost pr hN).map fun _ => pr
        match hit with
        | some pr => fams := fams ++ [{ cores := pr, k := hN }]
        | none =>
          match branchCert comp hN with
          | some f => fams := fams ++ [f]
          | none =>
            let single : List Fam := if kLP > fam.length then [{ cores := lpC, k := kLP, w := lpW, D := lpD }]
              else fam.map fun c => { cores := [c], k := 1 }
            match splitBlocks comp hN with
            | some bs => fams := fams ++ (if blocksTotal bs > blocksTotal single then bs else single)
            | none => fams := fams ++ single
  let cores := (fams.flatMap (·.cores)).eraseDups
  let blocks := fams.map fun f =>
    let U := (f.cores.flatten.eraseDups).mergeSort (· ≤ ·)
    let ids := f.cores.filterMap fun c => cores.idxOf? c
    { U, ids, f : CBlock }
  return { cores, blocks }

def badCert (k : Nat) : LBCert :=
  { cores := [[]], blocks := [{ U := [], ids := [0], f := { cores := [[]], k := k } }], hardBad := true }

structure Solved where
  k : Nat
  H : List Nat
  pot : Array Int
  known : List (List Nat)
  lb : LBCert
  exact : Bool := true
  deriving Inhabited

/-- 求最优；none = 硬约束本身矛盾。seed：已知在此问题下仍成立的核。 -/
def DProb.solve (p : DProb) (seed : List (List Nat)) : Option Solved := do
  match p.check (fun _ => false) with
  | .error _ => none
  | .ok _ =>
    let f ← p.ihs seed 10000
    let lb := lbCert f.cores
    return { k := f.H.length, H := f.H, pot := f.pot, known := f.cores, lb, exact := f.exact }

/-- 加硬约束后的问题。 -/
def DProb.withHard (p : DProb) (extra : List Edge) : DProb := { p with hard := p.hard ++ extra.toArray }

/-- 把第 s 条软约束变成硬约束（软的位置留空）。 -/
def DProb.keepStmt (p : DProb) (s : Nat) : DProb :=
  { p with hard := p.hard ++ p.soft[s]!.toArray, soft := p.soft.set! s [] }

/-! ## 分析 -/

structure Metric where
  name : String
  key : String
  hardStmts : List Nat
  softStmts : List Nat
  /-- 额外的硬约束：明言主线年差的方向部分（时间不倒流） -/
  extraHard : List Edge := []
  deriving Inhabited

def Chron.metrics (c : Chron) : List Metric :=
  let all := List.range c.stmts.size
  let mainA := fun (v : Nat) => v < c.anchors.size && !c.anchors[v]!.flash
  let tl := fun i => c.stmts[i]!.kind == "ydiff" && c.stmts[i]!.basis != "explicit" && mainA c.stmts[i]!.x && mainA c.stmts[i]!.y
  let expl := all.filter fun i => c.stmts[i]!.kind == "ydiff" && c.stmts[i]!.basis == "explicit" && mainA c.stmts[i]!.x && mainA c.stmts[i]!.y
  let dir : List Edge := expl.flatMap fun i =>
    let s := c.stmts[i]!
    (match s.lo with | some l => if l ≥ 0 then [(s.y, s.x, 0)] else [] | none => []) ++
    (match s.hi with | some h => if h ≤ 0 then [(s.x, s.y, 0)] else [] | none => [])
  [ { name := "主线时序为硬", key := "T", hardStmts := all.filter tl, softStmts := all.filter (!tl ·), extraHard := dir.eraseDups },
    { name := "全部为软", key := "A", hardStmts := [], softStmts := all } ]

def Chron.prob (c : Chron) (m : Metric) : DProb :=
  { nv := c.nv, hard := (m.hardStmts.flatMap fun i => c.stmts[i]!.edges).toArray ++ m.extraHard.toArray,
    soft := (m.softStmts.map fun i => c.stmts[i]!.edges).toArray }

structure Query where
  id : String
  desc : String
  x : Nat
  y : Nat
  /-- 值 v ⟺ a y − a x = v − shift -/
  shift : Int
  wlo : Int
  whi : Int
  deriving Inhabited

/-- 查询里的锚点：直接给 id，或给 {ch, para}（取该回 cite 段号不超过 para 的最后一个主线锚点）。 -/
def Chron.anchorRef (c : Chron) (j : Json) (ctx : String) : Except String Nat := do
  match j with
  | .str s =>
    match c.anchors.findIdx? (·.id == s) with
    | some i => pure i
    | none => throw s!"{ctx}：未定义的锚点 {s}"
  | _ =>
    let ch ← reqNat j "ch" ctx
    let para ← reqNat j "para" ctx
    let cand := (List.range c.anchors.size).filter fun i =>
      let a := c.anchors[i]!
      a.ch == ch && !a.flash && (a.cite.map (·.para)).getD 0 ≤ para
    match cand.getLast? with
    | some i => pure i
    | none =>
      match (List.range c.anchors.size).find? (fun i => c.anchors[i]!.ch == ch && !c.anchors[i]!.flash) with
      | some i => pure i
      | none => throw s!"{ctx}：第{ch}回没有主线锚点"

def Chron.parseQueries (c : Chron) (j : Json) : Except String (List Query) := do
  let qs ← arrField j "queries" "queries"
  qs.mapM fun q => do
    let id ← reqStr q "id" "query"
    let ctx := s!"查询 {id}"
    let desc := (← optStr q "desc" ctx).getD id
    let kind ← oneOf (← reqStr q "kind" ctx) ["age", "agediff", "span"] "kind" ctx
    let (wl, wh) ← parseRange q "window" ctx
    let wlo := wl.getD 0
    let whi := wh.getD 0
    let pv : String → Except String Nat := fun r =>
      match c.persons.findIdx? (·.id == r) with
      | some j => pure (c.pv j)
      | none => throw s!"{ctx}：未定义的人物 {r}"
    let fld : String → Except String Json := fun k =>
      match getField q k with
      | some v => pure v
      | none => throw s!"{ctx}：缺少字段 {k}"
    if kind == "age" then
      let p ← pv (← reqStr q "person" ctx)
      let t ← c.anchorRef (← fld "at") ctx
      -- unit = elapsed：取满年（日级标注里即历日坐标），不加虚岁的 1
      let unit := (← optStr q "unit" ctx).getD "sui"
      pure { id, desc, x := p, y := t, shift := (if unit == "elapsed" then 0 else 1), wlo, whi }
    else if kind == "agediff" then
      let p ← pv (← reqStr q "older" ctx)
      let r ← pv (← reqStr q "younger" ctx)
      pure { id, desc, x := p, y := r, shift := 0, wlo, whi }
    else
      let f ← c.anchorRef (← fld "from") ctx
      let t ← c.anchorRef (← fld "to") ctx
      pure { id, desc, x := f, y := t, shift := 0, wlo, whi }

def fixD (x y : Nat) (v : Int) : List Edge := [(x, y, v), (y, x, -v)]

/-- 一次带额外硬约束的求解。 -/
structure Probe where
  label : String
  extra : List Edge
  res : Option Solved
  deriving Inhabited

def Probe.cost (pr : Probe) : Option Nat := pr.res.map (·.k)

/-- 0 = 有证书地排除（下界 > k）；1 = 可取（见证世界恰为 k）；2 = 未定。 -/
def Probe.status (pr : Probe) (k : Nat) : Nat :=
  match pr.res with
  | none => 0
  | some x => if x.lb.total > k then 0 else if x.k == k then 1 else 2

def Probe.costStr (pr : Probe) : String :=
  match pr.res with
  | none => "矛盾"
  | some x => if x.lb.total == x.k then toString x.k else s!"{x.lb.total}–{x.k}{if x.exact then "*" else ""}"

structure QResult where
  q : Query
  vals : List (Int × Probe)
  below : Probe
  above : Probe
  /-- 有证书地排除的区间 (下端, 上端, 探针)；none 表示无穷。 -/
  runs : List (Option Int × Option Int × Probe) := []
  deriving Inhabited

/-- 区间 lo ≤ 值 ≤ hi 的硬约束（值 = a y − a x + shift）；与证书里的 bandDiff / 单边同形。 -/
def qBand (q : Query) (lo hi : Option Int) : List Edge :=
  (match hi with | some h => [(q.x, q.y, h - q.shift)] | none => []) ++
  (match lo with | some l => [(q.y, q.x, -(l - q.shift))] | none => [])

def QResult.covered (qr : QResult) (lo hi : Option Int) : Bool :=
  qr.runs.any fun (rl, rh, _) =>
    (match rl, lo with | none, _ => true | some a, some b => a ≤ b | some _, none => false) &&
    (match rh, hi with | none, _ => true | some a, some b => b ≤ a | some _, none => false)

/-- 每格 (标签, 状态)：0 = 有证书地排除；1 = 可取（有见证世界）；2 = 未定。 -/
def QResult.cells (qr : QResult) (k : Nat) : List (String × Nat) :=
  let st := fun (lo hi : Option Int) (pr : Probe) =>
    if qr.covered lo hi then 0 else if pr.status k == 1 then 1 else 2
  [(qr.below.label, st none (some (qr.q.wlo - 1)) qr.below)] ++
  qr.vals.map (fun (v, pr) => (toString v, st (some v) (some v) pr)) ++
  [(qr.above.label, st (some (qr.q.whi + 1)) none qr.above)]

def QResult.okStr (qr : QResult) (k : Nat) : String × List String :=
  let cs := qr.cells k
  (", ".intercalate ((cs.filter (·.2 == 1)).map (·.1)), (cs.filter (·.2 == 2)).map (·.1))

structure Forced where
  s : Nat
  res : Option Solved     -- none：保留它与硬约束本身矛盾
  deriving Inhabited

structure MResult where
  m : Metric
  p : DProb
  sol : Option Solved
  forced : List Forced
  pairs : List (Nat × Nat)          -- 两两直接矛盾（软约束编号）
  queries : List QResult
  /-- 求解器认为保留它代价更高、但证书没覆盖的：(软编号, 下界, 上界, 上界是否已证最优) -/
  fdiag : List (Nat × Nat × Nat × Bool) := []
  deriving Inhabited

def Chron.vertsOf (c : Chron) (s : CStmt) : List Nat := [s.x, s.y].filter (· ≥ c.anchors.size)

def Chron.analyzeMetric (c : Chron) (m : Metric) (qs : List Query) : MResult := Id.run do
  let p := c.prob m
  let sol := p.solve []
  let mut forced : List Forced := []
  let mut fdiag : List (Nat × Nat × Nat × Bool) := []
  let mut pairs : List (Nat × Nat) := []
  let mut qres : List QResult := []
  match sol with
  | none => pure ()
  | some sv =>
    let certified := sv.lb.total == sv.k
    for s in (if certified then sv.H else []) do
      let p' := p.keepStmt s
      let seed := sv.known.filter fun c => !c.contains s
      match p'.solve seed with
      | none => forced := forced ++ [{ s, res := none }]
      | some r =>
        if r.lb.total > sv.k then forced := forced ++ [{ s, res := some r }]
        else if r.k > sv.k then fdiag := fdiag ++ [(s, r.lb.total, r.k, r.exact)]
    -- 两两直接矛盾：只查涉及共同人物的数字陈述
    let n := m.softStmts.length
    for i in [0:n] do
      for j in [i + 1:n] do
        let si := c.stmts[m.softStmts[i]!]!
        let sj := c.stmts[m.softStmts[j]!]!
        if si.kind != "ydiff" && sj.kind != "ydiff" &&
           (c.vertsOf si).any (fun v => (c.vertsOf sj).contains v) then
          if !p.feasible (fun k => k == i || k == j) then pairs := pairs ++ [(i, j)]
    for q in (if certified then qs else []) do
      let mut vals : List (Int × Probe) := []
      for d in [0:(q.whi - q.wlo + 1).toNat] do
        let v := q.wlo + d
        let ex := qBand q (some v) (some v)
        vals := vals ++ [(v, { label := s!"={v}", extra := ex, res := (p.withHard ex).solve (sv.known) })]
      let exB := qBand q none (some (q.wlo - 1))
      let exA := qBand q (some (q.whi + 1)) none
      let below : Probe := { label := s!"≤{q.wlo - 1}", extra := exB, res := (p.withHard exB).solve sv.known }
      let above : Probe := { label := s!"≥{q.whi + 1}", extra := exA, res := (p.withHard exA).solve sv.known }
      -- 连续的“求解器认为代价 > k”的格并成区间，每段只出一份证书；区间证不出再逐格
      let cellsL : List (Option Int × Option Int × Probe) :=
        [(none, some (q.wlo - 1), below)] ++ vals.map (fun (v, pr) => (some v, some v, pr)) ++ [(some (q.whi + 1), none, above)]
      let cand := fun (pr : Probe) => match pr.res with
        | none => true
        | some x => x.lb.total > sv.k || (x.exact && x.k > sv.k)
      let certOK := fun (pr : Probe) => match pr.res with
        | none => true
        | some x => x.lb.total > sv.k
      let mut groups : List (List (Option Int × Option Int × Probe)) := []
      let mut cur : List (Option Int × Option Int × Probe) := []
      for cell in cellsL do
        if cand cell.2.2 then cur := cur ++ [cell]
        else
          if !cur.isEmpty then groups := groups ++ [cur]
          cur := []
      if !cur.isEmpty then groups := groups ++ [cur]
      let mut runs : List (Option Int × Option Int × Probe) := []
      for g in groups do
        let lo := g.head!.1
        let hi := g.getLast!.2.1
        if g.length == 1 && certOK g.head!.2.2 then runs := runs ++ [g.head!]
        else
          let ex := qBand q lo hi
          let pr : Probe := { label := "run", extra := ex, res := (p.withHard ex).solve sv.known }
          if certOK pr then runs := runs ++ [(lo, hi, pr)]
          else runs := runs ++ g.filter (fun cell => certOK cell.2.2)
      qres := qres ++ [{ q := q, vals := vals, below := below, above := above, runs := runs }]
  return { m, p, sol, forced, pairs, queries := qres, fdiag }

/-! ### 纪年：只用硬约束推出的年份范围 -/

/-- 单源最短路（Bellman-Ford）；none = 不可达。 -/
def spFrom (n : Nat) (es : Array Edge) (src : Nat) : Array (Option Int) := Id.run do
  let mut d : Array (Option Int) := (Array.replicate n none).set! src (some 0)
  for _ in [0:n] do
    let mut ch := false
    for (u, v, w) in es do
      match d[u]! with
      | some du =>
        match d[v]! with
        | some dv => if du + w < dv then d := d.set! v (some (du + w)); ch := true
        | none => d := d.set! v (some (du + w)); ch := true
      | none => pure ()
    if !ch then break
  return d

/-- 相对参照顶点 ref 的取值范围 [−d(v→ref), d(ref→v)]。 -/
def ranges (n : Nat) (es : Array Edge) (ref : Nat) : Array (Option Int × Option Int) :=
  let up := spFrom n es ref
  let rev := spFrom n (es.map fun (u, v, w) => (v, u, w)) ref
  (Array.range n).map fun v => ((rev[v]!).map (fun x => -x), up[v]!)

structure Analysis where
  results : List MResult
  ref : Nat
  deriving Inhabited

def Chron.refAnchor (c : Chron) : Nat :=
  let m := c.chapters.min?.getD 0
  ((List.range c.anchors.size).find? fun i => c.anchors[i]!.ch == m && !c.anchors[i]!.flash).getD 0

def Chron.analyze (c : Chron) (qs : List Query) (keys : List String := ["T", "A"]) : Analysis :=
  { results := (c.metrics.filter (keys.contains ·.key)).map (c.analyzeMetric · qs), ref := c.refAnchor }

/-! ## 报告 -/

def optIntStr (o : Option Int) (inf : String) : String :=
  match o with | some x => toString x | none => inf

def Chron.firstMain (c : Chron) (ch : Nat) : Option Nat :=
  (List.range c.anchors.size).find? fun i => c.anchors[i]!.ch == ch && !c.anchors[i]!.flash

def Chron.cycleText (c : Chron) (m : Metric) (cyc : List TEdge) : List String :=
  cyc.map fun ((u, v, w), t) =>
    let who := match t with
      | some i => c.line m.softStmts[i]!
      | none => "（硬约束：叙事时序）"
    s!"      {c.vname v} − {c.vname u} ≤ {w}    ← {who}"

def renderChron (c : Chron) (a : Analysis) (lint : List Violation) (title : String) : String := Id.run do
  let mut L : Array String := #[]
  L := L.push s!"══ {title} · 年代学分析（litcheck chrono）══"
  L := L.push ""
  let byKind := fun k => (c.stmts.toList.filter (·.kind == k)).length
  let byBasis := fun b => (c.stmts.toList.filter fun s => s.kind == "ydiff" && s.basis == b).length
  L := L.push s!"数据：{c.chapters.length} 回，{c.anchors.size} 个时间锚点，{c.persons.size} 个人物，{c.stmts.size} 条陈述"
  L := L.push s!"  年差 ydiff {byKind "ydiff"}（明言 {byBasis "explicit"}、季节推断 {byBasis "season"}、叙述先后 {byBasis "order"}）· 年龄 age {byKind "age"} · 年龄差 agediff {byKind "agediff"}"
  let errs := lint.filter isErr
  L := L.push s!"格式与引文：{errs.length} 处错误"
  for v in errs.take 20 do L := L.push (renderViolation v)
  L := L.push ""
  -- 纪年（T 的硬约束）
  match a.results.head? with
  | none => pure ()
  | some r0 =>
    let rg := ranges c.nv r0.p.hard a.ref
    L := L.push s!"一、叙事纪年（只用季节、叙述先后推出的年差；以 {c.anchors[a.ref]!.id} 所在之年为第 0 年）"
    let mut row : Array String := #[]
    for ch in c.chapters do
      match c.firstMain ch with
      | some i =>
        let (lo, hi) := rg[i]!
        let s := match lo, hi with
          | some l, some h => if l == h then toString l else s!"{l}～{h}"
          | some l, none => s!"≥{l}"
          | none, some h => s!"≤{h}"
          | none, none => "?"
        row := row.push s!"{ch}回:{s}"
      | none => pure ()
    for chunk in (List.range ((row.size + 9) / 10)) do
      L := L.push ("  " ++ "  ".intercalate ((row.toList.drop (chunk * 10)).take 10))
    L := L.push ""
  for r in a.results do
    L := L.push s!"二、最少错误数 · 度量 {r.m.key}「{r.m.name}」（硬约束 {r.m.hardStmts.length} 条{if r.m.extraHard.isEmpty then "" else s!" + 明言主线年差的方向 {r.m.extraHard.length} 条"}，可错陈述 {r.m.softStmts.length} 条）"
    match r.sol with
    | none =>
      L := L.push "  硬约束本身矛盾（下面的负环全由硬约束组成）："
      match r.p.check (fun _ => false) with
      | .error cyc =>
        let gap := -((cyc.map (·.1.2.2)).foldl (· + ·) 0)
        L := L.push s!"    负环（差 {gap} 年）："
        L := L ++ (c.cycleText r.m cyc).toArray
      | .ok _ => pure ()
    | some sv =>
      if sv.k == 0 then
        L := L.push "  全部陈述可以同时成立：没有年代矛盾。"
      else
        if sv.lb.total == sv.k then
          L := L.push s!"  最少要认定 {sv.k} 条陈述有误（下界 {sv.lb.total}：{sv.lb.cores.length} 个核分 {sv.lb.blocks.length} 块；上界：见证世界恰违反 {sv.k} 条）。"
        else
          L := L.push s!"  最少错误数在 {sv.lb.total} 到 {sv.k} 之间（下界有证书；上界为见证世界；{if sv.exact then "求解器已证最优为上界，但证书只覆盖到下界" else "求解器在预算内未证最优"}；故不做必弃与取值分析）。"
          for comp in components sv.known.eraseDups do
            let (h, ex) := hsCompE comp
            let (_, kx) := packFull comp
            let sizes := (comp.map (·.length)).mergeSort (· ≤ ·)
            L := L.push s!"    分量：{comp.length} 个核，{comp.flatten.eraseDups.length} 个元素，最小命中 {h.length}{if ex then "" else "?"}，装箱 {kx}，不交核 {(disjointFamily comp).length}，核长 {sizes}"
        L := L.push "  一种最优方案放弃："
        for i in sv.H do L := L.push s!"    · {c.line r.m.softStmts[i]!}"
        L := L.push s!"  【必弃】每一种最优方案都放弃的（{r.forced.length} 条）："
        for f in r.forced do
          let why := match f.res with
            | none => "保留它与硬约束直接矛盾"
            | some x => if x.lb.total == x.k then s!"保留它至少错 {x.k} 条" else s!"保留它至少错 {x.lb.total} 条"
          L := L.push s!"    ✗ {c.line r.m.softStmts[f.s]!}（{why}）"
        for (s, lb, ub, ex) in r.fdiag do
          L := L.push s!"    ? {c.line r.m.softStmts[s]!}（求解器：保留它最少错 {ub} 条{if ex then "（已证最优）" else ""}；证书下界只到 {lb}）"
        L := L.push s!"  矛盾（极小核，{sv.lb.cores.length} 个；每个核里的陈述不能同时成立）："
        let mut ci := 0
        for core in sv.lb.cores do
          ci := ci + 1
          L := L.push s!"   核 {ci}：{core.length} 条"
          match r.p.check (fun i => core.contains i) with
          | .error cyc =>
            let gap := -((cyc.map (·.1.2.2)).foldl (· + ·) 0)
            L := L.push s!"    负环（差 {gap} 年）："
            L := L ++ (c.cycleText r.m cyc).toArray
          | .ok _ => L := L.push "    （内部错误：核可行）"
      if !r.pairs.isEmpty then
        L := L.push s!"  两两直接矛盾的数字陈述（{r.pairs.length} 对）："
        for (i, j) in r.pairs.take 60 do
          L := L.push s!"    {c.stmts[r.m.softStmts[i]!]!.id} ⟂ {c.stmts[r.m.softStmts[j]!]!.id}"
      -- 见证世界里的年龄
      let ref := a.ref
      let y0 := sv.pot[ref]!
      L := L.push "  见证世界（一种最优方案；年份相对第 0 年）："
      let mut row : Array String := #[]
      for ch in c.chapters do
        match c.firstMain ch with
        | some i => row := row.push s!"{ch}回:{sv.pot[i]! - y0}"
        | none => pure ()
      for chunk in (List.range ((row.size + 9) / 10)) do
        L := L.push ("    " ++ "  ".intercalate ((row.toList.drop (chunk * 10)).take 10))
      let used := (c.stmts.toList.filter (·.kind != "ydiff")).flatMap (c.vertsOf ·) |>.eraseDups
      let mut brow : Array String := #[]
      for v in used do brow := brow.push s!"{c.persons[v - c.anchors.size]!.name}生于{sv.pot[v]! - y0}"
      for chunk in (List.range ((brow.size + 7) / 8)) do
        L := L.push ("    " ++ "  ".intercalate ((brow.toList.drop (chunk * 8)).take 8))
      -- 查询
      for qr in r.queries do
        L := L.push s!"  查询「{qr.q.desc}」：每个取值下的最少错误数（最优为 {sv.k}）"
        let cs := fun (pr : Probe) => pr.costStr
        let cells := [s!"{qr.below.label}:{cs qr.below}"] ++ qr.vals.map (fun (v, pr) => s!"{v}:{cs pr}") ++ [s!"{qr.above.label}:{cs qr.above}"]
        L := L.push ("    " ++ "  ".intercalate cells)
        let (okS, und) := qr.okStr sv.k
        L := L.push s!"    ⟹ 一切最优方案中只能取：{okS}{if und.isEmpty then "" else s!"（未定：{", ".intercalate und}）"}"
    L := L.push ""
  -- 召回提示
  let rec_ := lint.filter fun v => v.rule == "C4.recall"
  if !rec_.isEmpty then
    L := L.push s!"附：召回提示 {rec_.length} 条（含年龄字样却未被引用的段落）"
  return "\n".intercalate L.toList

/-! ## 证书 -/

def intL (x : Int) : String := if x < 0 then s!"({x})" else toString x
def edgeL (e : Edge) : String := s!"({e.1}, {e.2.1}, {e.2.2})"
def edgesL (es : List Edge) : String := "[" ++ ", ".intercalate (es.map edgeL) ++ "]"
def natsL (xs : List Nat) : String := "[" ++ ", ".intercalate (xs.map toString) ++ "]"

def ETree.render : ETree → String
  | .lp w => "BTree.lp [" ++ ", ".intercalate (w.map fun (i, v) => s!"({i}, {v})") ++ "]"
  | .split x y n => s!"BTree.split {x} (" ++ y.render ++ ") (" ++ n.render ++ ")"

/-- 二分 if 树：var < mid ? 左 : 右。 -/
partial def binTree (vals : Array String) (var : String) (lo hi : Nat) : String :=
  if hi ≤ lo + 1 then vals[lo]!
  else
    let mid := (lo + hi) / 2
    s!"(if {var} < {mid} then {binTree vals var lo mid} else {binTree vals var mid hi})"

def potL (pot : Array Int) : String :=
  if pot.isEmpty then "fun _ => 0" else s!"fun v => {binTree (pot.map intL) "v" 0 pot.size}"

def forallMemC (listDef : String) (thms : List String) : String :=
  if thms.isEmpty then s!"(by intro x hx; simp [{listDef}] at hx)"
  else if thms.length == 1 then
    s!"(by intro x hx; simp only [{listDef}, List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; exact {thms.head!})"
  else
    let pats := " | ".intercalate (thms.map fun _ => "h")
    let tries := " | ".intercalate (thms.map fun t => s!"exact {t}")
    s!"(by intro x hx; simp only [{listDef}, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx; " ++
    s!"rcases hx with {pats} <;> subst h <;> first | {tries})"

def mblocksL (cores : List (List Nat)) (bs : List CBlock) : String :=
  "[" ++ ", ".intercalate (bs.map fun b =>
    "{ U := " ++ natsL b.U ++ ", cs := [" ++ ", ".intercalate (b.ids.map fun i => natsL cores[i]!) ++
    "], k := " ++ toString b.f.k ++ ", w := " ++ natsL b.f.w ++ ", D := " ++ toString b.f.D ++
    (match b.f.bt with | some t => ", bt := some (" ++ t.render ++ ")" | none => "") ++ " }") ++ "]"

/-- 输出下界证书：每个核一条定理，以及核表、块表。
    hardL：硬约束的 Lean 表达式（与 p.hard 一致）。
    base / bN / extraL：若 hardL = (bN ++ extraL)，则已在 bN 下证过的核直接用单调性 core_mono 搬过来。
    返回新的 L，以及本证书里 (核, 定理名)。 -/
def emitLB (L : Array String) (tag hardL sname : String) (p : DProb) (c : LBCert)
    (base : List (List Nat × String) := []) (bN : String := "") (extraL : Option String := none) :
    Array String × List (List Nat × String) := Id.run do
  let mut L := L
  let mut cn : Array String := #[]
  let mut made : List (List Nat × String) := []
  for ci in [0:c.cores.length] do
    let core := c.cores[ci]!
    let nm := s!"core_{tag}_{ci}"
    match extraL, base.lookup core with
    | some ex, some bnm =>
      L := L.push s!"theorem {nm} : IsCore (dHard {hardL}) (dSat {sname}) {natsL core} := core_mono {bN} {ex} {sname} _ {bnm}"
      cn := cn.push nm
      made := made ++ [(core, nm)]
    | _, _ =>
      match p.check (fun i => core.contains i) with
      | .error cyc =>
        let es := cyc.map (·.1)
        let u := (es.head?.map (·.1)).getD 0
        -- 每条边给出处下标（硬表第 j 条 / 第 i 条陈述第 k 条），内核只做查表
        let refs := cyc.map fun (e, src) => match src with
          | some i => s!".s {i} {((p.soft[i]!).toArray.findIdx? (· == e)).getD 0}"
          | none => s!".h {(p.hard.findIdx? (· == e)).getD p.hard.size}"
        L := L.push s!"theorem {nm} : IsCore (dHard {hardL}) (dSat {sname}) {natsL core} :="
        L := L.push s!"  diffCoreIx _ _ _ {u} [{", ".intercalate refs}] (by decide +kernel)"
        cn := cn.push nm
        made := made ++ [(core, nm)]
      | .ok _ => L := L.push s!"-- 内部错误：核 {natsL core} 可行"
  L := L.push s!"def cores_{tag} : List (List Nat) := [{", ".intercalate (c.cores.map natsL)}]"
  L := L.push s!"def blocks_{tag} : List MBlock := {mblocksL c.cores c.blocks}"
  L := L.push s!"theorem cores_ok_{tag} : ∀ c ∈ cores_{tag}, IsCore (dHard {hardL}) (dSat {sname}) c :="
  L := L.push s!"  {forallMemC s!"cores_{tag}" cn.toList}"
  return (L, made)

def lbArgs (n : Nat) (tag : String) : String :=
  s!"blocks_{tag} cores_{tag} (disjoint_of_B _ (by decide +kernel)) (by decide +kernel) (by decide +kernel) cores_ok_{tag} (by decide +kernel)"

def sanitize (s : String) : String :=
  String.ofList (s.toList.map fun c => if c.isAlphanum || c == '_' then c else '_')

def vtag (v : Int) : String := if v < 0 then s!"m{-v}" else toString v

/-- 区间 lo ≤ 值 ≤ hi 在证书里的写法（与 qBand 同边）。 -/
def bandL (q : Query) (lo hi : Option Int) : String :=
  match lo, hi with
  | some l, some h => s!"(bandDiff {q.x} {q.y} {intL (l - q.shift)} {intL (h - q.shift)})"
  | none, some h => s!"[({q.x}, {q.y}, {intL (h - q.shift)})]"
  | some l, none => s!"[({q.y}, {q.x}, {intL (-(l - q.shift))})]"
  | none, none => "[]"

def renderChronCert (c : Chron) (a : Analysis) (ns title : String) : String := Id.run do
  let mut L : Array String := #[]
  L := L.push "import LitCheck.Theory.Chrono"
  L := L.push ""
  L := L.push s!"/-! {title} · 年代学证书（litcheck chrono 生成）。全部由 decide 交给内核核对，不依赖求解器。"
  L := L.push ""
  L := L.push "  顶点："
  for v in [0:c.nv] do L := L.push s!"    {v}  {c.vname v}"
  L := L.push "  陈述（全局编号）："
  for i in [0:c.stmts.size] do L := L.push s!"    {i}  {c.line i}"
  L := L.push "-/"
  L := L.push "set_option maxRecDepth 200000"
  L := L.push "set_option maxHeartbeats 0"
  L := L.push "set_option linter.unusedSimpArgs false"
  L := L.push s!"namespace {ns}"
  L := L.push "open LitCheck.Theory.Repair LitCheck.Theory.Chrono"
  L := L.push ""
  for r in a.results do
    match r.sol with
    | none => pure ()
    | some sv =>
      let key := r.m.key
      let n := r.m.softStmts.length
      let hardE := r.m.hardStmts.flatMap (fun i => c.stmts[i]!.edges) ++ r.m.extraHard
      let bN := s!"B_{key}"
      let sN := s!"S_{key}"
      L := L.push s!"/-- 度量 {key}「{r.m.name}」的硬约束。 -/"
      L := L.push s!"def {bN} : List Edge := {edgesL hardE}"
      L := L.push s!"/-- 度量 {key} 的软约束：第 j 条 = 全局陈述 {natsL r.m.softStmts}[j]。 -/"
      let vals := (r.m.softStmts.map fun i => edgesL c.stmts[i]!.edges).toArray
      L := L.push s!"def {sN} : Nat → List Edge := fun i => {if vals.isEmpty then "[]" else binTree (vals.push "[]") "i" 0 (vals.size + 1)}"
      L := L.push ""
      let mut baseCores : List (List Nat × String) := []
      if sv.k == 0 then
        L := L.push s!"def w_{key} : Nat → Int := {potL sv.pot}"
        L := L.push s!"/-- 【{r.m.name}】全部陈述可以同时成立。 -/"
        L := L.push s!"theorem consistent_{key} : dHard {bN} w_{key} ∧ (violated {n} (dSat {sN}) w_{key}).length = 0 := ⟨by decide +kernel, by decide +kernel⟩"
      else
        let (L1, bc) := emitLB L key bN sN r.p sv.lb
        L := L1
        baseCores := bc
        L := L.push s!"def w_{key} : Nat → Int := {potL sv.pot}"
        if sv.lb.total == sv.k then
          L := L.push s!"/-- 【{r.m.name}】最少错误数恰为 {sv.k}。 -/"
          L := L.push s!"theorem min_{key} : IsMin {n} (dHard {bN}) (dSat {sN}) {sv.k} :="
          L := L.push s!"  isMin_of_mblocks {n} {bN} {sN} {lbArgs n key} {sv.k} (by decide +kernel) w_{key} (by decide +kernel) (by decide +kernel)"
        else
          L := L.push s!"/-- 【{r.m.name}】下界：任何满足硬约束的世界至少违反 {sv.lb.total} 条。 -/"
          L := L.push s!"theorem lb_{key} : ∀ a, dHard {bN} a → {sv.lb.total} ≤ (violated {n} (dSat {sN}) a).length :="
          L := L.push s!"  lb_of_mblocks {n} {bN} {sN} {lbArgs n key} {sv.lb.total} (by decide +kernel)"
          L := L.push s!"/-- 【{r.m.name}】上界：见证世界恰违反 {sv.k} 条。 -/"
          L := L.push s!"theorem ub_{key} : dHard {bN} w_{key} ∧ (violated {n} (dSat {sN}) w_{key}).length = {sv.k} := ⟨by decide +kernel, by decide +kernel⟩"
        for f in r.forced do
          let tag := s!"{key}_f{f.s}"
          let exL := s!"({sN} {f.s})"
          let hardL := s!"({bN} ++ {exL})"
          let cert := match f.res with
            | some x => x.lb
            | none => badCert (sv.k + 1)
          let p' := r.p.keepStmt f.s
          L := (emitLB L tag hardL sN p' cert baseCores bN (some exL)).1
          L := L.push s!"/-- 【{r.m.name}】每一种最优方案都放弃：{c.line r.m.softStmts[f.s]!} -/"
          L := L.push s!"theorem forced_{tag} : ∀ a, dHard {bN} a → (violated {n} (dSat {sN}) a).length = {sv.k} → dSat {sN} a {f.s} = false :="
          L := L.push s!"  forced_mblocks {n} {bN} {sN} {sv.k} {f.s} {lbArgs n tag} (by decide +kernel)"
      -- 查询（零舍弃时也出：一切全成立的方案中某量的取值范围）
      for qr in r.queries do
        let q := qr.q
        let qt := s!"{sanitize q.id}_{key}"
        let d := s!"a {q.y} - a {q.x}"
        L := L.push s!"/-! 查询「{q.desc}」：值 v ⟺ {d} = v − {q.shift} -/"
        -- 可取值只为每段连续值的两端出见证；段内其余值由程序求得，不另出证书。
        let attVs : Array Int := (qr.vals.filter (fun (v, pr) => !qr.covered (some v) (some v) && pr.status sv.k == 1 && pr.res.isSome)).map (·.1) |>.toArray
        let mut attEnds : Array Int := #[]
        let mut ai := 0
        while ai < attVs.size do
          let lo := attVs[ai]!
          let mut aj := ai
          while aj + 1 < attVs.size && attVs[aj + 1]! == attVs[aj]! + 1 do
            aj := aj + 1
          attEnds := attEnds.push lo
          if attVs[aj]! != lo then attEnds := attEnds.push attVs[aj]!
          ai := aj + 1
        for (v, pr) in qr.vals do
          if !qr.covered (some v) (some v) && pr.status sv.k == 1 && attEnds.contains v then
            match pr.res with
            | some x =>
              let tg := s!"{qt}_v{vtag v}"
              let exL := bandL q (some v) (some v)
              L := L.push s!"def w_{tg} : Nat → Int := {potL x.pot}"
              L := L.push s!"/-- 有一种最优方案取 {v}。 -/"
              L := L.push s!"theorem att_{tg} : ∃ a, dHard {bN} a ∧ (violated {n} (dSat {sN}) a).length = {sv.k} ∧ AllHold a {exL} = true :="
              L := L.push s!"  attained {n} {bN} {exL} {sN} {sv.k} w_{tg} (by decide +kernel) (by decide +kernel)"
            | none => pure ()
        let mut hyps : Array String := #[]
        let mut ri := 0
        for (lo, hi, pr) in qr.runs do
          ri := ri + 1
          let tg := s!"{qt}_r{ri}"
          let exL := bandL q lo hi
          let hardL := s!"({bN} ++ {exL})"
          let p' := r.p.withHard pr.extra
          let cert := match pr.res with
            | some x => x.lb
            | none => badCert (sv.k + 1)
          L := (emitLB L tg hardL sN p' cert baseCores bN (some exL)).1
          L := L.push s!"theorem excl_{tg} : ∀ a, dHard {bN} a → (violated {n} (dSat {sN}) a).length = {sv.k} → AllHold a {exL} = false :="
          L := L.push s!"  excluded_mblocks {n} {bN} {exL} {sN} {sv.k} {lbArgs n tg} (by decide +kernel)"
          let h := match lo, hi with
            | some l, some h => s!"band_false a {q.x} {q.y} {intL (l - q.shift)} {intL (h - q.shift)} (excl_{tg} a ha hk)"
            | none, some h => s!"single_false a {q.x} {q.y} {intL (h - q.shift)} (excl_{tg} a ha hk)"
            | some l, none => s!"single_false a {q.y} {q.x} {intL (-(l - q.shift))} (excl_{tg} a ha hk)"
            | none, none => ""
          if h != "" then hyps := hyps.push h
        -- 汇总：没被排除的格（可取或未定）
        let mut allowed : Array String := #[]
        let mut labels : Array String := #[]
        if !qr.covered none (some (q.wlo - 1)) then
          allowed := allowed.push s!"{d} ≤ {intL (q.wlo - 1 - q.shift)}"
          labels := labels.push qr.below.label
        -- 连续的未排除值合成一段区间，免得析取式过长
        let allowVs : Array Int := ((qr.vals.filter (fun (v, _) => !qr.covered (some v) (some v))).map (·.1)).toArray
        let mut ki := 0
        while ki < allowVs.size do
          let lo := allowVs[ki]!
          let mut kj := ki
          while kj + 1 < allowVs.size && allowVs[kj + 1]! == allowVs[kj]! + 1 do
            kj := kj + 1
          let hi := allowVs[kj]!
          if hi == lo then
            allowed := allowed.push s!"{d} = {intL (lo - q.shift)}"
            labels := labels.push (toString lo)
          else
            allowed := allowed.push s!"({intL (lo - q.shift)} ≤ {d} ∧ {d} ≤ {intL (hi - q.shift)})"
            labels := labels.push s!"{lo}–{hi}"
          ki := kj + 1
        if !qr.covered (some (q.whi + 1)) none then
          allowed := allowed.push s!"{intL (q.whi + 1 - q.shift)} ≤ {d}"
          labels := labels.push qr.above.label
        if !hyps.isEmpty && !allowed.isEmpty then
          L := L.push s!"/-- 【{r.m.name}】一切最优方案中，{q.desc} ∈ \{{", ".intercalate labels.toList}}。 -/"
          L := L.push s!"theorem range_{qt} : ∀ a, dHard {bN} a → (violated {n} (dSat {sN}) a).length = {sv.k} → {" ∨ ".intercalate allowed.toList} := by"
          L := L.push "  intro a ha hk"
          let mut gi := 0
          for h in hyps do
            gi := gi + 1
            L := L.push s!"  have g{gi} := {h}"
          L := L.push "  omega"
      L := L.push ""
  L := L.push s!"end {ns}"
  return "\n".intercalate L.toList ++ "\n"

/-! ## 敏感性：年龄容差（虚岁/周岁、约数） -/

/-- 每条 age 的下限减 dn、上限加 up（只改约束，不改显示的原文数字）。 -/
def Chron.widen (c : Chron) (dn up : Nat) : Chron :=
  { c with stmts := c.stmts.map fun s =>
      if s.kind == "age" then { s with lo := s.lo.map (· - dn), hi := s.hi.map (· + up) } else s }

/-! ## 读法（敏感性分析）

  readings.json：{"overrides": [{"quote": "十五六七歲", "kind": "age", "lo": null, "hi": 17, "note": "…"}]}
  引文含 quote（且类型相符）的每条陈述：给出 lo/hi 就改成新的原文数字（null = 去掉这一端），
  "drop": true 则整条删去。没给的字段不变。 -/

structure Reading where
  quote : String
  kind : Option String := none
  lo : Option (Option Int) := none
  hi : Option (Option Int) := none
  drop : Bool := false
  note : String := ""
  /-- 给出时只按陈述 id 命中（同一句话分给多人时，只改其中一人） -/
  sid : Option String := none
  deriving Inhabited

def parseReadings (j : Json) : Except String (List Reading) := do
  let os ← arrField j "overrides" "readings"
  os.mapM fun o => do
    let sid ← optStr o "sid" "readings"
    let quote := (← optStr o "quote" "readings").getD ""
    if quote.isEmpty && sid.isNone then throw "readings：每条读法要有 quote 或 sid"
    let kind ← optStr o "kind" "readings"
    -- 这里要区分“没写”与“写了 null”（getField 把两者都当作没有）
    let num := fun (k : String) => match o.getObjVal? k with
      | .error _ => pure none
      | .ok .null => pure (some none)
      | .ok v => match v.getInt? with
        | .ok i => pure (some (some i))
        | .error _ => throw s!"readings：{k} 应为整数或 null"
    let lo ← num "lo"
    let hi ← num "hi"
    let drop := match getField o "drop" with | some (.bool b) => b | _ => false
    let note := (← optStr o "note" "readings").getD ""
    pure { quote, kind, lo, hi, drop, note, sid }

def Reading.hits (r : Reading) (s : CStmt) : Bool :=
  (match r.sid with
   | some i => s.id == i
   | none => match s.cite with | some e => (e.quote.splitOn r.quote).length > 1 | none => false) &&
  (match r.kind with | some k => s.kind == k | none => true)

/-- 套用读法；返回新数据与每条读法命中的陈述数。 -/
def Chron.applyReadings (c : Chron) (rs : List Reading) : Chron × List Nat :=
  let shiftOf := fun (s : CStmt) => match s.rlo, s.lo with
    | some r, some l => r - l
    | _, _ => match s.rhi, s.hi with
      | some r, some h => r - h
      | _, _ => if s.kind == "age" then 1 else 0
  let edit := fun (s : CStmt) => rs.foldl (fun (acc : Option CStmt) r =>
    match acc with
    | none => none
    | some s =>
      if !r.hits s then some s
      else if r.drop then none
      else
        let sh := shiftOf s
        let s1 := match r.lo with
          | some nl => { s with rlo := nl, lo := nl.map (· - sh) }
          | none => s
        let s2 := match r.hi with
          | some nh => { s1 with rhi := nh, hi := nh.map (· - sh) }
          | none => s1
        some s2) (some s)
  let counts := rs.map fun r => (c.stmts.toList.filter r.hits).length
  ({ c with stmts := (c.stmts.toList.filterMap edit).toArray }, counts)

/-! ## 锚点清单（给衔接环节） -/

def Chron.anchorList (c : Chron) : String := Id.run do
  let mut L : Array String := #[]
  for a in c.anchors do
    if c.chapters.contains a.ch then
      let q := match a.cite with
        | some e => s!"¶{e.para}「{e.quote}」"
        | none => ""
      L := L.push s!"{a.id}\t第{a.ch}回\t{if a.flash then "往事" else "主线"}\t{a.whenS}\t{a.desc}\t{q}"
  return "\n".intercalate L.toList

/-! ## 两组标注的比对 -/

def Chron.pid (c : Chron) (v : Nat) : String :=
  if v ≥ c.anchors.size then c.persons[v - c.anchors.size]!.id else c.anchors[v]!.id

def Chron.skey (c : Chron) (s : CStmt) : String :=
  match s.kind with
  | "age" => s!"age|{c.pid s.x}"
  | "agediff" => s!"agediff|{c.pid s.x}|{c.pid s.y}"
  | _ => s!"ydiff|{s.basis}"

def CStmt.para (s : CStmt) : Nat := (s.cite.map (·.para)).getD 0

def CStmt.numeric (s : CStmt) : Bool := s.kind != "ydiff" || s.basis == "explicit"

def natDist (a b : Nat) : Nat := if a ≥ b then a - b else b - a

def Chron.pkey (c : Chron) (v : Nat) : String :=
  let id := c.pid v
  if id.startsWith "x_" then "x" else id

/-- 规范形 (键, 下界, 上界)：年差取非负走向；年龄差按人物 id 排序；非主要人物不比 id。 -/
def Chron.canon (c : Chron) (s : CStmt) : String × Option Int × Option Int :=
  let neg := fun (o : Option Int) => o.map (fun x => -x)
  match s.kind with
  | "age" => (s!"age|{c.pkey s.x}", s.rlo, s.rhi)
  | "agediff" =>
    let p := c.pkey s.x
    let q := c.pkey s.y
    if q < p then (s!"agediff|{q}|{p}", neg s.rhi, neg s.rlo) else (s!"agediff|{p}|{q}", s.rlo, s.rhi)
  | _ =>
    let flip := match s.rhi with
      | some h => h < 0 || (h == 0 && s.rlo != some 0)
      | none => false
    if flip then (s!"ydiff|{s.basis}", neg s.rhi, neg s.rlo) else (s!"ydiff|{s.basis}", s.rlo, s.rhi)

/-- 贪心匹配：规范形同键、同回、段号相差 ≤ 1；先配段号与数值都相同的。 -/
def matchStmts (a b : Chron) (ia ib : List Nat) : List (Nat × Nat × Bool) := Id.run do
  let mut cands : Array (Nat × Nat × Nat) := #[]
  for i in ia do
    let s := a.stmts[i]!
    for j in ib do
      let t := b.stmts[j]!
      let cs := a.canon s
      let ct := b.canon t
      if s.kind == t.kind && cs.1 == ct.1 && s.ch == t.ch && natDist s.para t.para ≤ 1 then
        let same := cs.2 == ct.2
        let sc := (if s.para == t.para then 0 else 2) + (if same then 0 else 1)
        cands := cands.push (sc, i, j)
  let sorted := cands.qsort (fun x y => x.1 < y.1)
  let mut usedA : List Nat := []
  let mut usedB : List Nat := []
  let mut out : List (Nat × Nat × Bool) := []
  for (_, i, j) in sorted do
    if !usedA.contains i && !usedB.contains j then
      usedA := i :: usedA
      usedB := j :: usedB
      let s := a.stmts[i]!
      let t := b.stmts[j]!
      out := out ++ [(i, j, (a.canon s).2 == (b.canon t).2)]
  return out

def MResult.forcedGlobal (r : MResult) : List Nat := r.forced.map fun f => r.m.softStmts[f.s]!

def renderCompare (a b : Chron) (ra rb : Analysis) (nameA nameB : String) : String := Id.run do
  let mut L : Array String := #[]
  L := L.push s!"══ 两组独立标注的比对：{nameA} vs {nameB} ══"
  L := L.push ""
  let cnt := fun (c : Chron) (k : String) => (c.stmts.toList.filter (·.kind == k)).length
  L := L.push s!"规模：{nameA} {a.anchors.size} 锚点 / {a.stmts.size} 陈述（ydiff {cnt a "ydiff"}、age {cnt a "age"}、agediff {cnt a "agediff"}）"
  L := L.push s!"      {nameB} {b.anchors.size} 锚点 / {b.stmts.size} 陈述（ydiff {cnt b "ydiff"}、age {cnt b "age"}、agediff {cnt b "agediff"}）"
  -- 数字陈述
  let na := (List.range a.stmts.size).filter fun i => a.stmts[i]!.numeric
  let nb := (List.range b.stmts.size).filter fun i => b.stmts[i]!.numeric
  let mt := matchStmts a b na nb
  let same := (mt.filter (·.2.2)).length
  let jac := if na.length + nb.length == mt.length then 100 else mt.length * 100 / (na.length + nb.length - mt.length)
  L := L.push ""
  L := L.push s!"一、数字陈述（年龄、年龄差、明言年数）：{nameA} {na.length} 条，{nameB} {nb.length} 条；配上 {mt.length} 对（其中数值完全相同 {same} 对）；Jaccard {jac}%"
  for kind in ["age", "agediff", "ydiff"] do
    let ka := na.filter fun i => a.stmts[i]!.kind == kind
    let kb := nb.filter fun i => b.stmts[i]!.kind == kind
    let km := mt.filter fun (i, _, _) => a.stmts[i]!.kind == kind
    L := L.push s!"  {kind}：{ka.length} / {kb.length}，配上 {km.length}，数值相同 {(km.filter (·.2.2)).length}"
  let diffVal := mt.filter fun (_, _, s) => !s
  if !diffVal.isEmpty then
    L := L.push s!"  配上但数值不同（{diffVal.length}）："
    for (i, j, _) in diffVal do
      L := L.push s!"    {a.line i}"
      L := L.push s!"    {b.line j}"
  let onlyA := na.filter fun i => !mt.any (·.1 == i)
  let onlyB := nb.filter fun j => !mt.any (·.2.1 == j)
  L := L.push s!"  只有 {nameA} 记的（{onlyA.length}）："
  for i in onlyA do L := L.push s!"    {a.line i}"
  L := L.push s!"  只有 {nameB} 记的（{onlyB.length}）："
  for j in onlyB do L := L.push s!"    {b.line j}"
  -- 纪年
  L := L.push ""
  L := L.push "二、叙事纪年（各组以第一个主线锚点为第 0 年；只用季节与叙述先后）"
  match ra.results.head?, rb.results.head? with
  | some r0, some r1 =>
    let ga := ranges a.nv r0.p.hard ra.ref
    let gb := ranges b.nv r1.p.hard rb.ref
    let fmt := fun (o : Option Int × Option Int) => match o with
      | (some l, some h) => if l == h then toString l else s!"{l}～{h}"
      | (some l, none) => s!"≥{l}"
      | (none, some h) => s!"≤{h}"
      | (none, none) => "?"
    let mut row : Array String := #[]
    let mut agree := 0
    let mut both := 0
    for ch in a.chapters do
      match a.firstMain ch, b.firstMain ch with
      | some i, some j =>
        let x := fmt ga[i]!
        let y := fmt gb[j]!
        both := both + 1
        if x == y then agree := agree + 1
        row := row.push s!"{ch}:{x}{if x == y then "" else s!"|{y}"}"
      | _, _ => pure ()
    L := L.push s!"  两组相同 {agree}/{both} 回（不同处写作 {nameA}|{nameB}）"
    for chunk in (List.range ((row.size + 9) / 10)) do
      L := L.push ("  " ++ "  ".intercalate ((row.toList.drop (chunk * 10)).take 10))
  | _, _ => pure ()
  -- 分析结论
  L := L.push ""
  L := L.push "三、分析结论"
  for (r0, r1) in ra.results.zip rb.results do
    let kStr := fun (r : MResult) => match r.sol with
      | none => "硬约束矛盾"
      | some sv => if sv.lb.total == sv.k then toString sv.k else s!"{sv.lb.total}–{sv.k}"
    let k0 := kStr r0
    let k1 := kStr r1
    L := L.push s!"  度量 {r0.m.key}「{r0.m.name}」：最少错误数 {nameA} {k0}，{nameB} {k1}"
    let fa := r0.forcedGlobal
    let fb := r1.forcedGlobal
    let fm := matchStmts a b fa fb
    L := L.push s!"    必弃：{nameA} {fa.length} 条，{nameB} {fb.length} 条，两组都必弃 {fm.length} 条"
    for (i, j, _) in fm do
      L := L.push s!"      ✓ {a.line i}"
      L := L.push s!"        {b.line j}"
    for i in fa.filter (fun i => !fm.any (·.1 == i)) do L := L.push s!"      {nameA} 独有：{a.line i}"
    for j in fb.filter (fun j => !fm.any (·.2.1 == j)) do L := L.push s!"      {nameB} 独有：{b.line j}"
    for (q0, q1) in r0.queries.zip r1.queries do
      let okSet := fun (r : MResult) (q : QResult) =>
        match r.sol with
        | none => "—"
        | some sv =>
          let (okS, und) := q.okStr sv.k
          "{" ++ okS ++ "}" ++ (if und.isEmpty then "" else s!"（未定 {", ".intercalate und}）")
      L := L.push s!"    查询「{q0.q.desc}」：{nameA} {okSet r0 q0}，{nameB} {okSet r1 q1}"
  return "\n".intercalate L.toList

/-! ## 成书层次扫描：把一段连续章回 [a, b] 当作另一稿的材料

  块内陈述单独成一个世界，块外陈述成另一个世界，各自求度量 T 下的最少错误数。
  只用求解器（不出证书），用于探索；结论要再用证书核实。 -/

/-- 只用求解器：(最少错误数, 是否已证最优)；none = 硬约束本身矛盾。 -/
def DProb.solveK (p : DProb) : Option (Nat × Bool) :=
  match p.check (fun _ => false) with
  | .error _ => none
  | .ok _ => (p.ihs [] 10000).map fun f => (f.H.length, f.exact)

def Chron.restrict (c : Chron) (keep : CStmt → Bool) : Chron := { c with stmts := c.stmts.filter keep }

def Chron.kMetric (c : Chron) (key : String) : Option (Nat × Bool) :=
  match c.metrics.find? (·.key == key) with
  | some m => (c.prob m).solveK
  | none => none

structure ScanRow where
  a : Nat
  b : Nat
  nin : Nat
  kin : Option (Nat × Bool)
  kout : Option (Nat × Bool)
  deriving Inhabited

def kStr (o : Option (Nat × Bool)) : String :=
  match o with
  | none => "bad"
  | some (k, ex) => if ex then toString k else s!"{k}?"

/-- 主线时间线陈述（度量 T 的硬约束）：季节、叙述先后推出的主线年差。 -/
def Chron.isTimeline (c : Chron) (s : CStmt) : Bool :=
  let mainA := fun (v : Nat) => v < c.anchors.size && !c.anchors[v]!.flash
  s.kind == "ydiff" && s.basis != "explicit" && mainA s.x && mainA s.y

/-- 所有长度 ≤ maxLen 的连续块，多线程求解。shared = true 时块内、块外两个世界共用全部主线时间线，
    只按块划分其余陈述（年龄、年龄差、明言年差、闪回）。 -/
def Chron.blockScan (c : Chron) (key : String) (maxLen : Nat) (shared : Bool := true) : List ScanRow :=
  let chs := c.chapters.mergeSort (· ≤ ·)
  let lo := chs.headD 1
  let hi := chs.getLastD 1
  let blocks := (List.range (hi - lo + 1)).flatMap fun i =>
    (List.range maxLen).filterMap fun d =>
      let a := lo + i
      let b := a + d
      if b ≤ hi then some (a, b) else none
  let tasks := blocks.map fun (a, b) => Task.spawn fun _ =>
    let inB := fun (s : CStmt) => a ≤ s.ch && s.ch ≤ b
    let tl := fun (s : CStmt) => shared && c.isTimeline s
    let cin := c.restrict (fun s => tl s || inB s)
    { a, b, nin := (c.stmts.toList.filter fun s => inB s && !tl s).length, kin := cin.kMetric key,
      kout := (c.restrict (fun s => tl s || !inB s)).kMetric key : ScanRow }
  tasks.map Task.get

def renderScan (rows : List ScanRow) (k0 : Option (Nat × Bool)) : String := Id.run do
  let mut L : Array String := #[s!"# 全书 k = {kStr k0}", "a\tb\tlen\tn_in\tk_in\tk_out\ttotal"]
  for r in rows do
    let tot := match r.kin, r.kout with
      | some (x, _), some (y, _) => toString (x + y)
      | _, _ => "bad"
    L := L.push s!"{r.a}\t{r.b}\t{r.b - r.a + 1}\t{r.nin}\t{kStr r.kin}\t{kStr r.kout}\t{tot}"
  return "\n".intercalate L.toList
/-- "2-5,49" → 章回集合。 -/
def parseChSet (spec : String) : List Nat :=
  (spec.splitOn ",").flatMap fun part =>
    match part.splitOn "-" with
    | [a] => (a.toNat?).toList
    | [a, b] =>
      match a.toNat?, b.toNat? with
      | some x, some y => (List.range (y + 1 - x)).map (x + ·)
      | _, _ => []
    | _ => []

/-- 一个世界的最优删除集：(k, 是否最优, 被删陈述的说明行)。 -/
def Chron.optLines (c : Chron) (key : String) : Option (Nat × Bool × List String) :=
  match c.metrics.find? (·.key == key) with
  | none => none
  | some m =>
    let p := c.prob m
    match p.check (fun _ => false) with
    | .error _ => none
    | .ok _ => (p.ihs [] 10000).map fun f => (f.H.length, f.exact, f.H.map fun i => c.line m.softStmts[i]!)

/-- 稿层检验：层 = 给定章回集合；层内、层外各成一个世界（共用主线时间线）。 -/
def Chron.layerReport (c : Chron) (key : String) (layer : List Nat) : String := Id.run do
  let inL := fun (s : CStmt) => layer.contains s.ch
  let tl := fun (s : CStmt) => c.isTimeline s
  let cin := c.restrict (fun s => tl s || inL s)
  let cout := c.restrict (fun s => tl s || !inL s)
  let nin := (c.stmts.toList.filter fun s => inL s && !tl s).length
  let tIn := Task.spawn fun _ => cin.optLines key
  let tOut := Task.spawn fun _ => cout.optLines key
  let tAll := Task.spawn fun _ => c.optLines key
  let mut L : Array String := #[]
  let secL := fun (nm : String) (r : Option (Nat × Bool × List String)) => Id.run do
    let mut A : Array String := #[]
    match r with
    | none => A := A.push s!"{nm}：硬约束矛盾"
    | some (k, ex, ls) =>
      A := A.push s!"{nm}：最少错 {k} 条{if ex then "" else "（未证最优）"}"
      for l in ls do A := A.push s!"    · {l}"
    return A
  L := L ++ secL "全书" tAll.get
  L := L.push s!"层 = 第 {layer} 回（层内非时间线陈述 {nin} 条）"
  L := L ++ secL "层内" tIn.get
  L := L ++ secL "层外" tOut.get
  return "\n".intercalate L.toList
structure SetRow where
  set : List Nat
  nin : Nat
  kin : Option (Nat × Bool)
  kout : Option (Nat × Bool)
  deriving Inhabited

/-- 一批章回集合，各自当作稿层求 层内 + 层外（共用主线时间线），多线程、分批。 -/
def Chron.setScan (c : Chron) (key : String) (sets : List (List Nat)) : List SetRow := Id.run do
  let mut out : Array SetRow := #[]
  let mut rest := sets
  while !rest.isEmpty do
    let batch := rest.take 2048
    rest := rest.drop 2048
    let tasks := batch.map fun st => Task.spawn fun _ =>
      let inL := fun (s : CStmt) => st.contains s.ch
      let tl := fun (s : CStmt) => c.isTimeline s
      { set := st, nin := (c.stmts.toList.filter fun s => inL s && !tl s).length,
        kin := (c.restrict (fun s => tl s || inL s)).kMetric key,
        kout := (c.restrict (fun s => tl s || !inL s)).kMetric key : SetRow }
    for t in tasks do out := out.push t.get
  return out.toList

/-- 不超过两个连续块之并（每块长 ≤ maxLen，总长 ≤ maxTot）。 -/
def blockUnions (lo hi maxLen maxTot : Nat) : List (List Nat) :=
  let blocks := (List.range (hi - lo + 1)).flatMap fun i =>
    (List.range maxLen).filterMap fun d =>
      let a := lo + i
      if a + d ≤ hi then some ((List.range (d + 1)).map (a + ·)) else none
  let singles := blocks.filter (·.length ≤ maxTot)
  let pairs := blocks.flatMap fun b1 => blocks.filterMap fun b2 =>
    if b1.getLast! + 1 < b2.head! && b1.length + b2.length ≤ maxTot then some (b1 ++ b2) else none
  singles ++ pairs

/-- 伪随机 k 元章回集合（线性同余，种子固定，可复现）。 -/
def randomSets (chs : List Nat) (size n seed : Nat) : List (List Nat) := Id.run do
  let arr := chs.toArray
  let mut st := seed
  let mut out : List (List Nat) := []
  for _ in [0:n] do
    let mut pick : List Nat := []
    while pick.length < size do
      st := (st * 6364136223846793005 + 1442695040888963407) % 18446744073709551616
      let ch := arr[(st / 65536) % arr.size]!
      if !pick.contains ch then pick := pick ++ [ch]
    out := out ++ [pick.mergeSort (· ≤ ·)]
  return out

def renderSetScan (rows : List SetRow) : String :=
  "\n".intercalate (rows.map fun r =>
    let tot := match r.kin, r.kout with
      | some (x, _), some (y, _) => toString (x + y)
      | _, _ => "bad"
    s!"{",".intercalate (r.set.map toString)}\t{r.set.length}\t{r.nin}\t{kStr r.kin}\t{kStr r.kout}\t{tot}")

/-- 逐条陈述：去掉它之后的最少错误数 kout，与把它当真（并入硬约束）的最少错误数 kin。
    kout = k − 1 ⟺ 它在某个最优修复里被放弃（可疑）；kin > k ⟺ 每个最优修复都放弃它（必弃）。 -/
def Chron.stmtScan (c : Chron) (key : String) :
    Option (Nat × List (Nat × Option (Nat × Bool) × Option (Nat × Bool))) :=
  match c.metrics.find? (·.key == key) with
  | none => none
  | some m =>
    let p := c.prob m
    match p.solveK with
    | none => none
    | some (k, _) =>
      let idx := List.range m.softStmts.length
      let ts := idx.map fun j => Task.spawn fun _ =>
        let pout : DProb := { p with soft := p.soft.set! j [] }
        (m.softStmts[j]!, pout.solveK, (p.keepStmt j).solveK)
      some (k, ts.map Task.get)

def renderStmtScan (c : Chron) (k : Nat) (rows : List (Nat × Option (Nat × Bool) × Option (Nat × Bool))) : String := Id.run do
  let mut L : Array String := #[s!"# k = {k}", "id\tch\tkind\trlo\trhi\tk_out\tk_in\tquote"]
  for (i, ko, ki) in rows do
    let s := c.stmts[i]!
    let q := match s.cite with | some e => e.quote | none => ""
    let o := fun (v : Option Int) => match v with | some x => toString x | none => "-"
    L := L.push s!"{s.id}\t{s.ch}\t{s.kind}\t{o s.rlo}\t{o s.rhi}\t{kStr ko}\t{kStr ki}\t{q}"
  return "\n".intercalate L.toList ++ "\n"

end LitCheck.ChronoFile
