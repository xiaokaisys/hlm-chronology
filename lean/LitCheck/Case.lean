/-
  案卷分析（证词逻辑的应用层）：多个声音各执一词的文本——《藪の中》《罗生门》式结构、
  审判记录、口述史、红学里的“脂批 vs 正文”——把每个声音的陈述写成命题子句，然后回答：

    一、第一手证词（亲见、亲历）的完全刻画：哪些声音组合能同时成立？极大一致组合恰是哪些？
    二、确定的与不确定的：什么在每一种极大读法里都成立？什么随读法而变？
    三、各假说的最少否定数：要让某个假说成立，至少要认定几条陈述为假？哪几条是每种最优方案都必须否定的？

  求解器（DPLL、蕴含命中集 MaxSAT）是不受信任的；每个结论都附 Lean 证书：
    一 → `Testimony.characterize`（见证世界 + 核 + 覆盖检查）
    二 → `Testimony.necessary_of_core` / `possible_of_witness`
    三 → `Repair.isMin_of`（不相交核下界 + 见证上界）与 `Repair.forced_prop`

  陈述的种类：saw 亲见亲闻 · did 自述所为所想 · infer 推断 · belief 相信/猜测 · default 推定（frame 声音）。
  第一手 = saw ∪ did。
-/
import LitCheck.Model
import LitCheck.Kernel
import LitCheck.Theory.Testimony
import LitCheck.Theory.Repair
open Lean

namespace LitCheck.CaseFile
open LitCheck.Theory.Testimony

structure Atom where
  id : String
  desc : String
  deriving Inhabited

structure Voice where
  id : String
  name : String
  /-- witness 旁证 · party 当事人 · frame 推定（不是人物，是分析者补的常识） -/
  role : String := "witness"
  deriving Inhabited

structure Stmt where
  id : String
  voice : Nat
  kind : String
  gloss : String := ""
  clauses : List Clause
  cite : Option Evidence := none
  deriving Inhabited

structure Back where
  id : String
  gloss : String := ""
  clauses : List Clause
  cite : Option Evidence := none
  deriving Inhabited

structure Hyp where
  id : String
  name : String
  clauses : List Clause
  deriving Inhabited

structure CaseModel where
  title : String
  atoms : Array Atom
  voices : Array Voice
  background : Array Back
  stmts : Array Stmt
  hyps : List Hyp
  deriving Inhabited

def kinds : List String := ["saw", "did", "infer", "belief", "default"]
def firstHand (s : Stmt) : Bool := s.kind == "saw" || s.kind == "did"

def kindName : String → String
  | "saw" => "亲见亲闻" | "did" => "自述所为" | "infer" => "推断"
  | "belief" => "相信/猜测" | "default" => "推定" | k => k

/-! ## 解析 -/

def parseLit (atoms : Array Atom) (s ctx : String) : Except String Lit := do
  let t := trimWs s
  let (neg, name) :=
    match t.toList with
    | c :: rest => if c == '-' || c == '~' || c == '¬' then (true, trimWs (String.ofList rest)) else (false, t)
    | [] => (false, t)
  match atoms.findIdx? (·.id == name) with
  | some i => pure ⟨i, !neg⟩
  | none => throw s!"{ctx}：未声明的命题 {name}"

def parseClauseStr (atoms : Array Atom) (s ctx : String) : Except String Clause :=
  (s.splitOn "|").mapM (parseLit atoms · ctx)

/-- claim：一个字符串（一条子句，用 | 分隔析取项，- 表示否定）或字符串数组（合取）。 -/
def parseClaimField (atoms : Array Atom) (j : Json) (k ctx : String) : Except String (List Clause) :=
  match getField j k with
  | some (.str s) => do pure [← parseClauseStr atoms s ctx]
  | some (.arr a) => a.toList.mapM fun x =>
      match x with
      | .str s => parseClauseStr atoms s ctx
      | _ => throw s!"{ctx}：{k} 的元素应为字符串"
  | _ => throw s!"{ctx}：缺少字段 {k}（字符串或字符串数组）"

def parseCase (j : Json) : Except String CaseModel := do
  let title := (← optStr j "title" "案卷").getD "（无题）"
  let atoms ← (← arrField j "atoms" "案卷").toArray.mapM fun a => do
    let id ← reqStr a "id" "atoms"
    let desc ← reqStr a "desc" s!"atoms.{id}"
    pure ({ id, desc } : Atom)
  let voices ← (← arrField j "voices" "案卷").toArray.mapM fun v => do
    let id ← reqStr v "id" "voices"
    let name ← reqStr v "name" s!"voices.{id}"
    let role := (← optStr v "role" s!"voices.{id}").getD "witness"
    discard <| oneOf role ["witness", "party", "frame"] "role" s!"voices.{id}"
    pure ({ id, name, role } : Voice)
  let background ← (← arrField j "background" "案卷").toArray.mapM fun b => do
    let id ← reqStr b "id" "background"
    let ctx := s!"background.{id}"
    let clauses ← parseClaimField atoms b "claim" ctx
    let gloss := (← optStr b "gloss" ctx).getD ""
    let cite ← optEvidence b "cite" ctx
    pure ({ id, gloss, clauses, cite } : Back)
  let stmts ← (← arrField j "statements" "案卷").toArray.mapM fun s => do
    let id ← reqStr s "id" "statements"
    let ctx := s!"statements.{id}"
    let vid ← reqStr s "voice" ctx
    let voice ← match voices.findIdx? (·.id == vid) with
      | some i => pure i
      | none => throw s!"{ctx}：未声明的声音 {vid}"
    let kind ← oneOf (← reqStr s "kind" ctx) kinds "kind" ctx
    let clauses ← parseClaimField atoms s "claim" ctx
    let gloss := (← optStr s "gloss" ctx).getD ""
    let cite ← optEvidence s "cite" ctx
    pure ({ id, voice, kind, gloss, clauses, cite } : Stmt)
  let hyps ← (← arrField j "hypotheses" "案卷").mapM fun h => do
    let id ← reqStr h "id" "hypotheses"
    let name ← reqStr h "name" s!"hypotheses.{id}"
    let clauses ← parseClaimField atoms h "claim" s!"hypotheses.{id}"
    pure ({ id, name, clauses } : Hyp)
  -- 唯一性
  let dup (xs : List String) := xs.find? fun x => (xs.filter (· == x)).length > 1
  if let some d := dup (atoms.toList.map (·.id)) then throw s!"atoms：id {d} 重复"
  if let some d := dup (stmts.toList.map (·.id) ++ background.toList.map (·.id)) then throw s!"statements/background：id {d} 重复"
  return { title, atoms, voices, background, stmts, hyps }

/-! ## 求解器（不受信任；结论都由证书担保） -/

def assignL (cls : List Clause) (l : Lit) : List Clause :=
  cls.filterMap fun c => if c.contains l then none else some (c.filter (· != l.neg))

partial def dpll (cls : List Clause) (acc : List Lit) : Option (List Lit) :=
  if cls.any (·.isEmpty) then none
  else match cls.find? (·.length == 1) with
    | some (l :: _) => dpll (assignL cls l) (l :: acc)
    | _ =>
      match cls with
      | [] => some acc
      | c0 :: _ =>
        let c := cls.foldl (fun b d => if d.length < b.length then d else b) c0
        match c with
        | [] => none
        | l :: _ =>
          match dpll (assignL cls l) (l :: acc) with
          | some r => some r
          | none => dpll (assignL cls l.neg) (l.neg :: acc)

def solve (n : Nat) (cls : List Clause) : Option (List Bool) :=
  (dpll cls []).map fun acc => (List.range n).map fun v => acc.contains ⟨v, true⟩

def isSat (cls : List Clause) : Bool := (dpll cls []).isSome

def varsOf (cls : List Clause) : List Nat :=
  ((cls.flatMap (·.map (·.v))).eraseDups).mergeSort (· ≤ ·)

/-- 删除式极小化：units 与 fixed 合起来矛盾；逐个试删 unit，得到一个极小矛盾子集（返回保留的编号）。 -/
def minimize (fixed : List Clause) (units : Array (List Clause)) (cand : List Nat) : List Nat :=
  cand.foldl (fun keep i =>
    let rest := keep.erase i
    if isSat (fixed ++ rest.flatMap (fun j => units[j]!)) then keep else rest) cand

/-! ## 一、第一手证词的完全刻画 -/

def CaseModel.bg (cm : CaseModel) : List Clause := cm.background.toList.flatMap (·.clauses)

def CaseModel.people (cm : CaseModel) : List Nat :=
  (List.range cm.voices.size).filter fun v => cm.voices[v]!.role != "frame"

def CaseModel.fhOf (cm : CaseModel) (v : Nat) : List Nat :=
  (List.range cm.stmts.size).filter fun i => cm.stmts[i]!.voice == v && firstHand cm.stmts[i]!

def CaseModel.testimony (cm : CaseModel) (v : Nat) : List Clause :=
  (cm.fhOf v).flatMap fun i => cm.stmts[i]!.clauses

def CaseModel.clausesOfV (cm : CaseModel) (S : List Nat) : List Clause :=
  cm.bg ++ S.flatMap cm.testimony

/-- 一个核：用到的背景条目与陈述（编号），以及展开后的子句与变量。 -/
structure Core where
  backs : List Nat
  stmts : List Nat
  extra : List Clause := []
  clauses : List Clause
  deriving Inhabited

def Core.vars (c : Core) : List Nat := varsOf c.clauses

/-- 在背景 + 给定陈述 + extra 之下求一个极小核（单位 = 背景条目、陈述）。 -/
def CaseModel.coreOf (cm : CaseModel) (stmts : List Nat) (extra : List Clause) : Core :=
  let nb := cm.background.size
  let units : Array (List Clause) :=
    cm.background.map (·.clauses) ++ (stmts.map fun i => cm.stmts[i]!.clauses).toArray
  let keep := minimize extra units (List.range units.size)
  let backs := keep.filter (· < nb)
  let ss := (keep.filter (· ≥ nb)).map fun j => stmts[j - nb]!
  let clauses := backs.flatMap (fun b => cm.background[b]!.clauses) ++
    ss.flatMap (fun i => cm.stmts[i]!.clauses) ++ extra
  { backs, stmts := ss, extra, clauses }

structure Reading where
  voices : List Nat
  witness : List Bool
  deriving Inhabited

structure VoiceAnalysis where
  voices : List Nat
  readings : List Reading
  conflicts : List (List Nat × Core)
  deriving Inhabited

def CaseModel.voiceAnalysis (cm : CaseModel) : VoiceAnalysis :=
  let n := cm.atoms.size
  let vs := cm.people
  let subs := subsetsOf vs
  let cons (S : List Nat) := isSat (cm.clausesOfV S)
  let consSet := subs.filter cons
  let readings := consSet.filter fun S => vs.all fun v => S.contains v || !cons (vs.filter fun u => S.contains u || u == v)
  let incons := subs.filter (!cons ·)
  let minimal := incons.filter fun S => S.all fun v => cons (S.erase v)
  { voices := vs
    readings := readings.map fun S => { voices := S, witness := (solve n (cm.clausesOfV S)).getD [] }
    conflicts := minimal.map fun S => (S, cm.coreOf (S.flatMap cm.fhOf) []) }

/-! ## 二、确定的与不确定的 -/

inductive Status where
  | yes | no | open
  deriving BEq, Inhabited

structure Determinacy where
  atom : Nat
  per : List (Status × Option Core × Option (List Bool) × Option (List Bool))  -- 每种读法：状态、必然性的核、真/假见证
  deriving Inhabited

def CaseModel.determinacy (cm : CaseModel) (va : VoiceAnalysis) : List Determinacy :=
  let n := cm.atoms.size
  (List.range n).map fun v =>
    let per := va.readings.map fun r =>
      let cls := cm.clausesOfV r.voices
      let wT := solve n (cls ++ [[⟨v, true⟩]])
      let wF := solve n (cls ++ [[⟨v, false⟩]])
      let ss := r.voices.flatMap cm.fhOf
      match wT, wF with
      | some w, none => (Status.yes, some (cm.coreOf ss [[⟨v, false⟩]]), some w, none)
      | none, some w => (Status.no, some (cm.coreOf ss [[⟨v, true⟩]]), none, some w)
      | a, b => (Status.open, none, a, b)
    { atom := v, per }

/-! ## 三、最少否定数（蕴含命中集 MaxSAT） -/

def combos : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _, [] => []
  | k + 1, x :: xs => (combos k xs).map (x :: ·) ++ combos (k + 1) xs

def minHit (cores : List (List Nat)) : List Nat :=
  let U := (cores.flatten).eraseDups
  ((List.range (U.length + 1)).findSome? fun s =>
    (combos s U).find? fun H => cores.all fun c => c.any H.contains).getD U

/-- 软约束问题：hard 硬子句，soft[i] 第 i 条软约束（空表 = 不参与）。 -/
structure Problem where
  hard : List Clause
  soft : Array (List Clause)
  n : Nat

def Problem.coreIn (p : Problem) (keep : List Nat) : List Nat :=
  minimize p.hard p.soft keep

partial def Problem.ihs (p : Problem) (cores : List (List Nat)) (fuel : Nat) :
    Option (List Nat × List Bool × List (List Nat)) :=
  let H := minHit cores
  let keep := (List.range p.soft.size).filter fun i => !H.contains i && !p.soft[i]!.isEmpty
  match solve p.n (p.hard ++ keep.flatMap (fun i => p.soft[i]!)) with
  | some w => some (H, w, cores)
  | none =>
    if fuel == 0 then none
    else
      let c := p.coreIn keep
      if c.isEmpty then none else p.ihs (c :: cores) (fuel - 1)

/-- 不相交核：先在已知核里找最大的互不相交子族，再在剩余软约束里贪心补核。 -/
partial def Problem.disjointCores (p : Problem) (known : List (List Nat)) : List (List Nat) :=
  let idx := List.range known.length
  let best := (subsetsOf idx).foldl (fun (b : List Nat) s =>
    let fam := s.map fun i => known[i]!
    let ok := (List.range fam.length).all fun i => (List.range fam.length).all fun j =>
      i == j || fam[i]!.all fun x => !fam[j]!.contains x
    if ok && s.length > b.length then s else b) []
  let start := best.map fun i => known[i]!
  let rec extend (fam : List (List Nat)) (fuel : Nat) : List (List Nat) :=
    let used := fam.flatten
    let keep := (List.range p.soft.size).filter fun i => !used.contains i && !p.soft[i]!.isEmpty
    if fuel == 0 || isSat (p.hard ++ keep.flatMap (fun i => p.soft[i]!)) then fam
    else
      let c := p.coreIn keep
      if c.isEmpty then fam else extend (fam ++ [c]) (fuel - 1)
  extend start p.soft.size

/-- 下界证书：一组核（软约束编号）、各核用到的硬子句编号、按共享元素分成的块 (U, 核编号, k)。 -/
structure LBCert where
  cores : List (List Nat)
  backs : List (List Nat)
  blocks : List (List Nat × List Nat × Nat)
  deriving Inhabited

def LBCert.total (c : LBCert) : Nat := (c.blocks.map (·.2.2)).sum

structure RepairResult where
  k : Nat
  hit : List Nat
  witness : List Bool
  lb : LBCert
  forced : List (Nat × Option LBCert)   -- 必弃：陈述、保留它时代价 ≥ k+1 的证书
  deriving Inhabited

/-- 核用到的硬子句：在核的软约束固定的前提下，极小化硬子句。 -/
def Problem.hardOf (p : Problem) (c : List Nat) : List Nat :=
  let units := p.hard.toArray.map fun cl => [cl]
  minimize (c.flatMap fun i => p.soft[i]!) units (List.range units.size)

/-- 把核按共享元素分块，块内删去不影响命中数的核，得到块下界证书。 -/
def Problem.lbCert (p : Problem) (known : List (List Nat)) : LBCert :=
  let known := known.eraseDups
  let comps : List (List (List Nat)) := known.foldl (fun comps c =>
    let (touch, rest) := comps.partition fun comp => comp.any fun d => d.any c.contains
    (c :: touch.flatten) :: rest) []
  let pruned := comps.map fun comp =>
    let h := (minHit comp).length
    comp.foldl (fun keep c =>
      let rest := keep.erase c
      if (minHit rest).length == h then rest else keep) comp
  let cores := pruned.flatten
  let blocks := pruned.map fun comp =>
    let U := (comp.flatten.eraseDups).mergeSort (· ≤ ·)
    let ids := comp.filterMap fun c => cores.idxOf? c
    (U, ids, (minHit comp).length)
  { cores, backs := cores.map p.hardOf, blocks }

def Problem.repair (p : Problem) : Option RepairResult := do
  if !isSat p.hard then none
  let (H, w, known) ← p.ihs [] 300
  let k := H.length
  let forced := H.map fun s =>
    let p' : Problem := { p with hard := p.hard ++ p.soft[s]!, soft := p.soft.set! s [] }
    match p'.ihs [] 300 with
    | some (H', _, known') => if H'.length > k then (s, some (p'.lbCert known')) else (s, none)
    | none =>
      -- 保留第 s 条与硬约束本身矛盾：空核即证书（块 ([], [[]], k+1) 对任何 k 都成立）
      (s, some { cores := [[]], backs := [p'.hardOf []], blocks := [([], [0], k + 1)] })
  let forced := forced.filter fun (_, c) => c.isSome
  return { k, hit := H, witness := w, lb := p.lbCert known, forced }

/-! ## 汇总 -/

structure Metric where
  name : String
  stmts : List Nat     -- 参与计数的陈述（在 cm.stmts 中的编号）；软约束编号 = 在此表中的位置
  deriving Inhabited

structure HypResult where
  hyp : Hyp
  metric : Metric
  result : Option RepairResult
  deriving Inhabited

structure Analysis where
  va : VoiceAnalysis
  det : List Determinacy
  metrics : List Metric
  hyps : List Hyp       -- 含“不设假说”
  repairs : List HypResult
  /-- 两两冲突的强度：两个声音的第一手陈述之间，至少要否定几条才能相容（及一种最优方案）。 -/
  pairs : List (Nat × Nat × Nat × List Nat)
  deriving Inhabited

def CaseModel.analyze (cm : CaseModel) : Analysis :=
  let va := cm.voiceAnalysis
  let det := cm.determinacy va
  let metrics : List Metric := [
    { name := "全部陈述", stmts := List.range cm.stmts.size },
    { name := "仅第一手", stmts := (List.range cm.stmts.size).filter fun i => firstHand cm.stmts[i]! } ]
  let hyps := ({ id := "none", name := "不设假说", clauses := [] } : Hyp) :: cm.hyps
  let repairs := hyps.flatMap fun h => metrics.map fun m =>
    let p : Problem := { hard := cm.bg ++ h.clauses, soft := (m.stmts.map fun i => cm.stmts[i]!.clauses).toArray, n := cm.atoms.size }
    { hyp := h, metric := m, result := p.repair }
  let ppl := cm.people
  let pairs := ppl.flatMap fun u => (ppl.filter (· > u)).filterMap fun v =>
    let ss := cm.fhOf u ++ cm.fhOf v
    let p : Problem := { hard := cm.bg, soft := (ss.map fun i => cm.stmts[i]!.clauses).toArray, n := cm.atoms.size }
    match p.ihs [] 300 with
    | some (H, _, _) => if H.isEmpty then none else some (u, v, H.length, H.map fun j => ss[j]!)
    | none => none
  { va, det, metrics, hyps, repairs, pairs }

/-! ## 引文核对（K1） -/

def checkCaseCites (cm : CaseModel) (paras : Array String) : List Violation :=
  (cm.stmts.toList.filterMap fun s => s.cite.map fun ev => (s!"陈述 {s.id}", ev)) ++
  (cm.background.toList.filterMap fun b => b.cite.map fun ev => (s!"背景 {b.id}", ev))
  |>.flatMap fun (l, ev) => checkCite paras l ev

/-! ## 报告 -/

def CaseModel.vname (cm : CaseModel) (v : Nat) : String := cm.voices[v]!.name
def CaseModel.names (cm : CaseModel) (vs : List Nat) : String := "、".intercalate (vs.map cm.vname)

def citeStr (e : Option Evidence) : String :=
  match e with
  | some ev => s!"「{ev.quote}」（第 {ev.para} 段）"
  | none => ""

def CaseModel.stmtLine (cm : CaseModel) (i : Nat) : String :=
  let s := cm.stmts[i]!
  s!"{cm.vname s.voice}·{kindName s.kind}：{s.gloss}{citeStr s.cite}"

def CaseModel.backLine (cm : CaseModel) (b : Nat) : String :=
  let x := cm.background[b]!
  s!"背景：{x.gloss}{citeStr x.cite}"

def circled (i : Nat) : String :=
  match ["①", "②", "③", "④", "⑤", "⑥", "⑦", "⑧", "⑨", "⑩"][i]? with
  | some s => s
  | none => s!"({i + 1})"

def statusStr : Status → String
  | .yes => "真" | .no => "假" | .open => "未定"

def renderCase (cm : CaseModel) (a : Analysis) (cites : List Violation) : String := Id.run do
  let mut out : Array String := #[]
  let nfh := (List.range cm.stmts.size).filter (fun i => firstHand cm.stmts[i]!) |>.length
  out := out.push s!"《{cm.title}》证词分析"
  out := out.push s!"{cm.people.length} 个声音，{cm.stmts.size} 条陈述（第一手 {nfh} 条），{cm.background.size} 条背景，{cm.hyps.length} 个假说，{cm.atoms.size} 个命题"
  out := out.push s!"引文核对：{cites.length} 处问题"
  for v in cites do out := out.push s!"  [{v.rule}] {v.msg}"
  -- 一
  let rs := a.va.readings
  out := out.push ""
  out := out.push "一、第一手证词的完全刻画（只取亲见亲闻、自述所为；推断、相信、推定不计）"
  out := out.push s!"  极大一致组合恰有 {rs.length} 个（Lean 证书：一个声音子集一致 ⟺ 它含于其中之一；内核穷举全部 {(subsetsOf a.va.voices).length} 个子集核对）："
  for i in [0:rs.length] do
    let r := rs[i]!
    let out' := a.va.voices.filter (!r.voices.contains ·)
    out := out.push (s!"  {circled i} {cm.names r.voices}" ++ (if out'.isEmpty then "" else s!"　（不含：{cm.names out'}）"))
  out := out.push s!"  极小冲突 {a.va.conflicts.length} 组（任何一致的组合都不能同时包含一组里的全部声音）："
  for (S, c) in a.va.conflicts do
    out := out.push s!"  · {" × ".intercalate (S.map cm.vname)}"
    for i in c.stmts do out := out.push s!"      {cm.stmtLine i}"
    for b in c.backs do out := out.push s!"      {cm.backLine b}"
  out := out.push "  两两冲突的强度（两个声音的第一手陈述之间，至少要否定几条才能相容）："
  for (u, v, k, H) in a.pairs do
    out := out.push s!"  · {cm.vname u} × {cm.vname v}：{k} 条（例如否定 {", ".intercalate (H.map fun i => cm.stmts[i]!.id)}）"
  -- 二
  out := out.push ""
  out := out.push s!"二、确定的与不确定的（在 {rs.length} 种极大读法下逐个命题求必然性）"
  let fixed := a.det.filter fun d => d.per.all (·.1 == .yes) || d.per.all (·.1 == .no)
  let vary := a.det.filter fun d => !(d.per.all (·.1 == .yes) || d.per.all (·.1 == .no))
  out := out.push s!"  每一种读法都确定的（{fixed.length} 个）："
  for d in fixed do
    let val := if d.per.all (·.1 == .yes) then "真" else "假"
    let supp := d.per.map fun (_, c, _, _) =>
      let vs := ((c.map (·.stmts)).getD []).map (fun i => cm.stmts[i]!.voice) |>.eraseDups
      if vs.isEmpty then "背景" else cm.names vs
    let suppS := if supp.eraseDups.length == 1 then supp.head! else " / ".intercalate supp
    out := out.push s!"  · [{val}] {cm.atoms[d.atom]!.desc}　——依据：{suppS}"
  out := out.push s!"  随读法而变或未定的（{vary.length} 个）："
  for d in vary do
    let cells := (List.range d.per.length).map fun i => s!"{circled i}{statusStr d.per[i]!.1}"
    out := out.push s!"  · {cm.atoms[d.atom]!.desc}：{" ".intercalate cells}"
  -- 唯一少数：全部读法都确定、且只有这一种读法取另一个值的命题
  if rs.length ≥ 3 then
    let lone := (List.range rs.length).map fun i =>
      let xs := a.det.filter fun d =>
        d.per.all (·.1 != .open) &&
        (List.range d.per.length).all fun j => j == i || (d.per[j]!.1 != d.per[i]!.1)
        && (List.range d.per.length).all fun j => (List.range d.per.length).all fun k =>
             j == i || k == i || d.per[j]!.1 == d.per[k]!.1
      (i, xs)
    out := out.push "  各读法作为“唯一少数”的次数（全部读法都确定该命题，而只有这一种读法取另一值）："
    out := out.push ("  " ++ "  ".intercalate (lone.map fun (i, xs) => s!"{circled i}{xs.length}"))
    for (i, xs) in lone do
      out := out.push s!"    {circled i}：{"；".intercalate (xs.map fun d => cm.atoms[d.atom]!.desc)}"
  -- 三
  out := out.push ""
  out := out.push "三、各假说的最少否定数（要让假说成立，至少要认定几条陈述为假；“全部陈述”含推断与推定）"
  for h in a.hyps do
    let cells := a.metrics.map fun m =>
      match a.repairs.find? (fun r => r.hyp.id == h.id && r.metric.name == m.name) with
      | some { result := some r, .. } =>
        let tag := if r.lb.total == r.k then "（已证最优）" else s!"（下界 {r.lb.total}）"
        s!"{m.name} {r.k}{tag}"
      | _ => s!"{m.name} 不可能"
    out := out.push s!"  · {h.name}：{"；".intercalate cells}"
  for hr in a.repairs do
    match hr.result with
    | none => pure ()
    | some r =>
      out := out.push ""
      out := out.push s!"  【{hr.hyp.name} · {hr.metric.name}】最少否定 {r.k} 条；一种最优方案否定："
      for j in r.hit do
        let i := hr.metric.stmts[j]!
        let forcedMark := if r.forced.any (·.1 == j) then "【必弃】" else ""
        out := out.push s!"      {forcedMark}{cm.stmtLine i}"
      let alt := r.hit.filter fun j => !r.forced.any (·.1 == j)
      if !alt.isEmpty then
        out := out.push s!"      （未标【必弃】的 {alt.length} 条可换成别的陈述而代价不变）"
  return "\n".intercalate out.toList

/-! ## 证书 -/

def litL (l : Lit) : String := s!"⟨{l.v}, {l.pos}⟩"
def clauseL (c : Clause) : String := "[" ++ ", ".intercalate (c.map litL) ++ "]"
def clausesL (cs : List Clause) : String := "[" ++ ", ".intercalate (cs.map clauseL) ++ "]"
def natsL (xs : List Nat) : String := "[" ++ ", ".intercalate (xs.map toString) ++ "]"
def boolsL (w : List Bool) : String := "[" ++ ", ".intercalate (w.map toString) ++ "]"

/-- “∀ x ∈ xs, P x”：逐个用已证定理。 -/
def forallMem (listDef : String) (thms : List String) : String :=
  if thms.isEmpty then s!"(by intro x hx; simp [{listDef}] at hx)"
  else if thms.length == 1 then
    s!"(by intro x hx; simp only [{listDef}, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx; subst hx; exact {thms.head!})"
  else
    let pats := " | ".intercalate (thms.map fun _ => "h")
    let tries := " | ".intercalate (thms.map fun t => s!"exact {t}")
    s!"(by intro x hx; simp only [{listDef}, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx; " ++
    s!"rcases hx with {pats} <;> subst h <;> first | {tries})"

def blocksL (cores : List (List Nat)) (bs : List (List Nat × List Nat × Nat)) : String :=
  "[" ++ ", ".intercalate (bs.map fun (U, ids, k) =>
    s!"({natsL U}, [{", ".intercalate (ids.map fun i => natsL cores[i]!)}], {k})") ++ "]"

/-- 输出一个下界证书：各核的定理、核表、块表、“核表中每个都是核”。 -/
def emitLB (L : Array String) (tag hard sname : String) (hardList : List Clause)
    (stmtCls : Nat → List Clause) (c : LBCert) : Array String := Id.run do
  let mut L := L
  let mut cn : Array String := #[]
  for ci in [0:c.cores.length] do
    let core := c.cores[ci]!
    let bc := (c.backs[ci]!).map fun j => hardList[j]!
    let vs := varsOf (bc ++ core.flatMap stmtCls)
    let nm := s!"core_{tag}_{ci}"
    L := L.push s!"theorem {nm} : Repair.IsCore (Repair.propHard {hard}) (Repair.propSat {sname}) {natsL core} :="
    L := L.push s!"  Repair.propCore _ _ _ {clausesL bc} {natsL vs} (by decide) (by decide)"
    cn := cn.push nm
  L := L.push s!"def cores_{tag} : List (List Nat) := [{", ".intercalate (c.cores.map natsL)}]"
  L := L.push s!"def blocks_{tag} : Repair.Blocks := {blocksL c.cores c.blocks}"
  L := L.push s!"theorem cores_ok_{tag} : ∀ c ∈ cores_{tag}, Repair.IsCore (Repair.propHard {hard}) (Repair.propSat {sname}) c :="
  L := L.push s!"  {forallMem s!"cores_{tag}" cn.toList}"
  return L

def sanitize (s : String) : String :=
  String.ofList (s.toList.map fun c => if c.isAlphanum || c == '_' then c else '_')

def renderCaseCert (cm : CaseModel) (a : Analysis) (ns : String) : String := Id.run do
  let mut L : Array String := #[]
  L := L.push "import LitCheck.Theory.Testimony"
  L := L.push "import LitCheck.Theory.Repair"
  L := L.push ""
  L := L.push s!"/-! 《{cm.title}》证词分析证书（litcheck case 生成）。全部由 decide 交给内核核对，不依赖求解器。"
  L := L.push ""
  L := L.push "  命题变量："
  for i in [0:cm.atoms.size] do
    L := L.push s!"    {i}  {cm.atoms[i]!.id}：{cm.atoms[i]!.desc}"
  L := L.push "  声音："
  for v in [0:cm.voices.size] do
    L := L.push s!"    {v}  {cm.voices[v]!.name}（{cm.voices[v]!.role}）"
  L := L.push "-/"
  L := L.push "set_option maxRecDepth 100000"
  L := L.push s!"namespace {ns}"
  L := L.push "open LitCheck.Theory.Testimony LitCheck.Theory"
  L := L.push ""
  L := L.push "/-- 背景（硬约束）。 -/"
  L := L.push s!"def B : List Clause := {clausesL cm.bg}"
  L := L.push ""
  L := L.push "/-- 第一手证词：每个声音的亲见亲闻与自述所为。 -/"
  let tms := cm.people.map fun v => s!"⟨{v}, {clausesL (cm.testimony v)}⟩"
  L := L.push s!"def K : Case := \{ background := B, testimonies := [{", ".intercalate tms}] }"
  L := L.push s!"def voices : List Nat := {natsL a.va.voices}"
  let rs := a.va.readings
  L := L.push s!"def Ms : List (List Nat) := [{", ".intercalate (rs.map (natsL ·.voices))}]"
  L := L.push s!"def Cs : List (List Nat) := [{", ".intercalate (a.va.conflicts.map (natsL ·.1))}]"
  L := L.push ""
  let mut thms : Array String := #[]
  for i in [0:rs.length] do
    let r := rs[i]!
    L := L.push s!"theorem reading_{i} : Consistent K {natsL r.voices} :="
    L := L.push s!"  consistent_of_witness K _ {boolsL r.witness} (by decide)"
    thms := thms.push s!"reading_{i}"
  let mut cthms : Array String := #[]
  for i in [0:a.va.conflicts.length] do
    let (S, c) := a.va.conflicts[i]!
    L := L.push s!"theorem conflict_{i} : ¬ Consistent K {natsL S} :="
    L := L.push s!"  inconsistent_of_core K _ {natsL c.vars} {clausesL c.clauses} (by decide) (by decide)"
    cthms := cthms.push s!"conflict_{i}"
  L := L.push ""
  L := L.push s!"/-- 完全刻画：一个声音子集一致，当且仅当它含于这 {rs.length} 种读法之一。 -/"
  L := L.push "theorem readings : ∀ S ∈ subsetsOf voices, (Consistent K S ↔ ∃ M ∈ Ms, ∀ x ∈ S, x ∈ M) :="
  L := L.push s!"  characterize K voices Ms Cs {forallMem "Ms" thms.toList} {forallMem "Cs" cthms.toList} (by decide)"
  L := L.push ""
  -- 二：确定的事实
  let mut names : Array String := #["readings"]
  for d in a.det do
    let allYes := d.per.all (·.1 == .yes)
    let allNo := d.per.all (·.1 == .no)
    if allYes || allNo then
      let l : Lit := ⟨d.atom, allYes⟩
      let mut per : Array String := #[]
      for i in [0:rs.length] do
        match d.per[i]! with
        | (_, some c, _, _) =>
          let nm := s!"nec_{sanitize cm.atoms[d.atom]!.id}_{i}"
          L := L.push s!"theorem {nm} : Necessary K {natsL rs[i]!.voices} {litL l} :="
          L := L.push s!"  necessary_of_core K _ _ {natsL c.vars} {clausesL c.clauses} (by decide) (by decide)"
          per := per.push nm
        | _ => pure ()
      let nm := s!"fixed_{sanitize cm.atoms[d.atom]!.id}"
      L := L.push s!"/-- 每一种读法都{if allYes then "确定为真" else "确定为假"}：{cm.atoms[d.atom]!.desc} -/"
      L := L.push s!"theorem {nm} : ∀ M ∈ Ms, Necessary K M {litL l} := {forallMem "Ms" per.toList}"
      names := names.push nm
    else
      -- 随读法而变：在某读法下可真、在某读法下可假
      let iT := (List.range d.per.length).find? fun i => d.per[i]!.2.2.1.isSome
      let iF := (List.range d.per.length).find? fun i => d.per[i]!.2.2.2.isSome
      match iT, iF with
      | some i, some j =>
        let nm := s!"varies_{sanitize cm.atoms[d.atom]!.id}"
        let wT := d.per[i]!.2.2.1.getD []
        let wF := d.per[j]!.2.2.2.getD []
        L := L.push s!"/-- 不确定：{cm.atoms[d.atom]!.desc}——读法 {i + 1} 下可真，读法 {j + 1} 下可假。 -/"
        L := L.push s!"theorem {nm} : Possible K {natsL rs[i]!.voices} {litL ⟨d.atom, true⟩} ∧ Possible K {natsL rs[j]!.voices} {litL ⟨d.atom, false⟩} :="
        L := L.push s!"  ⟨possible_of_witness K _ _ {boolsL wT} (by decide), possible_of_witness K _ _ {boolsL wF} (by decide)⟩"
        names := names.push nm
      | _, _ => pure ()
  L := L.push ""
  -- 三：最少否定数
  for m in a.metrics do
    let sname := if m.name == "全部陈述" then "S_all" else "S_fh"
    L := L.push s!"/-- 软约束（{m.name}）：第 j 条 = 下列陈述。 -/"
    L := L.push s!"def {sname} : List (List Clause) := [{", ".intercalate (m.stmts.map fun i => clausesL cm.stmts[i]!.clauses)}]"
  for h in a.hyps do
    L := L.push s!"def H_{sanitize h.id} : List Clause := {clausesL h.clauses}"
  for hr in a.repairs do
    match hr.result with
    | none => pure ()
    | some r =>
      let sname := if hr.metric.name == "全部陈述" then "S_all" else "S_fh"
      let tag := s!"{sanitize hr.hyp.id}_{sname}"
      let hard := s!"(B ++ H_{sanitize hr.hyp.id})"
      let n := hr.metric.stmts.length
      let hardList := cm.bg ++ hr.hyp.clauses
      let stmtCls := fun (j : Nat) => cm.stmts[hr.metric.stmts[j]!]!.clauses
      L := emitLB L tag hard sname hardList stmtCls r.lb
      if r.lb.total == r.k then
        let nm := s!"min_{tag}"
        L := L.push s!"/-- 【{hr.hyp.name} · {hr.metric.name}】最少否定数恰为 {r.k}。 -/"
        L := L.push s!"theorem {nm} : Repair.IsMin {n} (Repair.propHard {hard}) (Repair.propSat {sname}) {r.k} :="
        L := L.push s!"  Repair.isMin_of_blocks {n} _ _ blocks_{tag} cores_{tag} (Repair.disjoint_of_B _ (by decide)) (by decide) (by decide) cores_ok_{tag} (by decide) {r.k} (by decide) (asgOfList {boolsL r.witness}) (by decide) (by decide)"
        names := names.push nm
        -- 必弃
        for (s, oc) in r.forced do
          match oc with
          | some c =>
            if c.total ≥ r.k + 1 then
              let tag' := s!"{tag}_f{s}"
              let hard' := s!"({hard} ++ {sname}.getD {s} [])"
              let hardList' := hardList ++ stmtCls s
              L := emitLB L tag' hard' sname hardList' stmtCls c
              let nm := s!"forced_{tag}_{s}"
              L := L.push s!"/-- 【{hr.hyp.name} · {hr.metric.name}】每一种最优方案都否定：{cm.stmtLine hr.metric.stmts[s]!} -/"
              L := L.push s!"theorem {nm} : ∀ a, Repair.propHard {hard} a → (Repair.violated {n} (Repair.propSat {sname}) a).length = {r.k} → Repair.propSat {sname} a {s} = false :="
              L := L.push s!"  Repair.forced_blocks {n} _ {sname} {r.k} {s} blocks_{tag'} cores_{tag'} (Repair.disjoint_of_B _ (by decide)) (by decide) (by decide) cores_ok_{tag'} (by decide) (by decide)"
              names := names.push nm
          | none => pure ()
      else
        let nm := s!"bounds_{tag}"
        L := L.push s!"/-- 【{hr.hyp.name} · {hr.metric.name}】{r.lb.total} ≤ 最少否定数 ≤ {r.k}。 -/"
        L := L.push s!"theorem {nm} : (∀ a, Repair.propHard {hard} a → Repair.Blocks.total blocks_{tag} ≤ (Repair.violated {n} (Repair.propSat {sname}) a).length) ∧ (∃ a, Repair.propHard {hard} a ∧ (Repair.violated {n} (Repair.propSat {sname}) a).length = {r.k}) :="
        L := L.push s!"  ⟨Repair.lower_bound_blocks {n} _ _ blocks_{tag} cores_{tag} (Repair.disjoint_of_B _ (by decide)) (by decide) (by decide) cores_ok_{tag} (by decide), asgOfList {boolsL r.witness}, by decide, by decide⟩"
        names := names.push nm
  L := L.push ""
  L := L.push s!"end {ns}"
  L := L.push ""
  for nm in names do
    L := L.push s!"#print axioms {ns}.{nm}"
  return "\n".intercalate L.toList ++ "\n"

end LitCheck.CaseFile
