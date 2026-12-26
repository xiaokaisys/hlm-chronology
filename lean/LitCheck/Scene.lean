/-
  场景模型：把标注翻译成 `Theory.Calculus.Narr`，用四源定理为每一处戏剧反讽找出来源。

    A7 反讽来源（四源定理）
      · 对每一处反讽，判定其来源：感知 / 时序 / 解释 / 互文（相对于读者推知该命题的依据，
        见 `four_sources_on`；定理保证每一处反讽至少有一个来源）。
      · 两种读者：初读者，与熟悉所本故事的读者（命题的 `prior` 字段）。对比两者的反讽。
      · 聚焦者豁免：对每个内聚焦段，核对 `focalizer_immunity` 的前提；前提成立时，
        “聚焦者在此范围内不可能成为反讽对象”对所有命题、所有位置成立——由定理推出，不是逐条检查。

  翻译约定（属于前提，写进报告）
    · 场景单元 = 有叙述者事件、话语或读者获知点的段落，按阅读顺序排列；
      场景时间 = 该段叙述者事件的最早故事时间（无事件则取话语时间，再无则取叙述的“此刻”）。
    · 在场者 = 该段叙述者事件的在场者（含位置推演）+ 该段话语的说话人与听者。
    · 符号：读者在命题的获知点得到“该命题的真值”；若标为【读者推断】，得到的是一条线索，
      读者由线索推出真值，人物（默认）不作这一推断。
    · 人物的证据：天然知情（holders、超常知者）+ 场外得知（learns、被告知、亲见揭示事件）+ 亲历的场景。
-/
import LitCheck.Narratology
import LitCheck.Theory.IronyCalculus

namespace LitCheck
open LitCheck.Theory
open LitCheck.Theory.Calculus

structure Scene where
  narr : Narr
  rules : List (List Nat × Nat)
  paras : List Nat
  nProps : Nat
  deriving Inhabited

def sceneParas (m : Model) : List Nat :=
  let ps := (m.events.filter (·.src.isNone)).map (·.cite.para) ++ m.claims.map (·.cite.para) ++
    m.props.filterMap readerAtOf
  sortBy (fun a b => decide (a < b)) ps.eraseDups

def toScene (m : Model) (paras : Array String) (informed : Bool) : Scene :=
  let ei := entityIdx m
  let pi := propIdx m
  let P := m.props.length
  let pres := presenceList m
  let ps := sceneParas m
  let idxs := List.range P
  -- 引语中的引语（嵌入叙述里人物的话）属于被讲述的世界，不开启新场景；没有新场景的段落沿用当前场景
  let step := fun (acc : List NUnit × Nat × List Nat) (n : Nat) =>
    let (out, prevT, prevW) := acc
    let narr := m.events.filter (fun e => e.src.isNone && e.cite.para == n)
    let cls := m.claims.filter (fun k => k.cite.para == n && (depthOf paras k.cite).getD 0 ≤ 1)
    let isScene := !narr.isEmpty || !cls.isEmpty
    -- 话语未标时间时，取当前场景的时间
    let ct := fun (k : Claim) => match k.t, k.during with
      | some x, _ => x
      | none, some ev => (eventT m ev).getD prevT
      | none, none => prevT
    let tau := match (narr.map (·.t)).min? with
      | some t => t
      | none => ((cls.map ct).min?).getD prevT
    let wit := if isScene then
        ((narr.flatMap (witnessesOf m pres)) ++ cls.flatMap (fun k => k.speaker :: k.hearers)).eraseDups.map ei
      else prevW
    let signs := idxs.filterMap fun i => match m.props[i]? with
      | some q => if readerAtOf q == some n then some (if q.inferred then P + i else i) else none
      | none => none
    (out ++ [({ tau, witnesses := wit, signs } : NUnit)], tau, wit)
  let (units, _, _) := ps.foldl step ([], 0, [])
  let prior := if informed then idxs.filter (fun i => (m.props[i]?.bind (·.prior)).isSome) else []
  let innate :=
    idxs.flatMap (fun i => match m.props[i]? with
      | some q => q.holders.map (fun h => (ei h, i))
      | none => []) ++
    (((m.permits.filter (·.kind == "knower")).flatMap (·.entities)).flatMap fun k => idxs.map (fun i => (ei k, i)))
  let offstage :=
    m.learns.map (fun l => (ei l.who, pi l.prop, learnT m l)) ++
    m.claims.flatMap (fun k => match k.prop with
      | some p => if k.stance == "affirm" then k.hearers.map (fun h => (ei h, pi p, claimT m k)) else []
      | none => []) ++
    m.events.flatMap (fun e => e.reveals.flatMap fun p => (witnessesOf m pres e).map (fun w => (ei w, pi p, e.t)))
  let rules := idxs.filterMap fun i => match m.props[i]? with
    | some q => if q.inferred && (readerAtOf q).isSome then some ([P + i], i) else none
    | none => none
  { narr := { units, prior, innate, offstage }, rules, paras := ps, nProps := P }

def Scene.R (s : Scene) : Capacity := horn s.rules
def naiveC : Nat → Capacity := fun _ => horn []

def posOf (xs : List Nat) (x : Nat) : Option Nat :=
  ((List.range xs.length).filter (fun i => xs[i]? == some x)).head?

def Scene.para (s : Scene) (k : Nat) : Nat := s.paras[k]?.getD 0
def Scene.unit (s : Scene) (k : Nat) : NUnit := s.narr.units[k]?.getD default

/-- 读者在第 k 单元推知 p 的最小依据：直接得知则为 p 本身，否则为线索。 -/
def Scene.support (s : Scene) (k p : Nat) : Option (List Nat) :=
  let ev := readerEv s.narr k
  if ev.contains p then some [p]
  else if ev.contains (s.nProps + p) then some [s.nProps + p]
  else none

def Scene.ironyAt (s : Scene) (c p k : Nat) : Bool := decide (Irony s.narr s.R naiveC c p k)

structure IronyHit where
  c : Nat
  p : Nat
  ks : List Nat
  deriving Inhabited

/-- 场景模型中的全部戏剧反讽（只计命题的利害相关者，与 A1 一致），按 (人物, 命题) 归并。 -/
def sceneIronies (m : Model) (s : Scene) : List IronyHit :=
  let hits := (List.range s.narr.units.length).flatMap fun k =>
    (s.unit k).witnesses.flatMap fun c =>
      (List.range s.nProps).filterMap fun p =>
        match m.props[p]? with
        | some q =>
          if q.truth != "open" && (q.about.map (entityIdx m)).contains c && s.ironyAt c p k then some (c, p, k) else none
        | none => none
  let keys := (hits.map fun (c, p, _) => (c, p)).eraseDups
  keys.map fun (c, p) => { c, p, ks := (hits.filter fun (c', p', _) => c' == c && p' == p).map (·.2.2) }

structure Sources where
  inter : Bool
  percept : List Nat   -- 读者获知、而人物不在场的单元
  temporal : List Nat  -- 读者获知、而场景时间晚于此刻的单元
  interp : Bool
  e0 : List Nat
  deriving Inhabited

def sourcesOf (s : Scene) (c p k : Nat) : Sources :=
  let e0 := (s.support k p).getD []
  let t := (s.unit k).tau
  let ce := charEv s.narr c t
  let pre := List.range (k + 1)
  let lacks (j : Nat) := e0.any fun x => (s.unit j).signs.contains x && !ce.contains x
  { inter := decide (IntertextualOn s.narr e0 c t),
    percept := pre.filter fun j => lacks j && !(s.unit j).witnesses.contains c,
    temporal := pre.filter fun j => lacks j && decide (t < (s.unit j).tau),
    interp := decide (InterpretiveOn naiveC e0 c p),
    e0 }

def unitCite (m : Model) (n : Nat) : List Evidence :=
  ((m.events.filter (fun e => e.src.isNone && e.cite.para == n)).map (·.cite) ++
   (m.claims.filter (·.cite.para == n)).map (·.cite)).take 1

def propCite (q : PropDecl) : List Evidence :=
  match q.readerAt with
  | some ev => [ev]
  | none => q.basis.take 1

def priorText (m : Model) (q : PropDecl) : String :=
  match q.prior with
  | some r => s!"{((m.intertexts.find? (·.id == r.src)).map (·.title)).getD r.src}「{r.quote}」"
  | none => ""

def describeSources (m : Model) (s : Scene) (who : String) (q : PropDecl) (k : Nat) (src : Sources) : List String :=
  let nm := nameOf m who
  let t := (s.unit k).tau
  let paraList (js : List Nat) := "、".intercalate ((js.map s.para).eraseDups.map (fun n => s!"第 {n} 段"))
  (if src.inter then [s!"互文——熟悉所本故事的读者早已知道（{priorText m q}）"] else []) ++
  (if src.percept.isEmpty then [] else
    [s!"感知——读者在{paraList src.percept}得知，其时「{nm}」不在场"]) ++
  (if src.temporal.isEmpty then [] else
    [s!"时序——读者在{paraList src.temporal}得知的是故事时间更晚（t={((src.temporal.map (fun j => (s.unit j).tau)).foldl max 0)}）的事，此处叙述回到 t={t}"]) ++
  (if src.interp then [s!"解释——「{nm}」亲历了读者据以推断的场景，却没有作出这一推断"] else [])

def ironyLine (m : Model) (s : Scene) (h : IronyHit) : String × List Evidence :=
  let who := entAt m h.c
  let q := propAt m h.p
  let k := h.ks.headD 0
  let src := sourcesOf s h.c h.p k
  let not := if q.truth == "false" then s!"不知「{q.text}」是假的" else s!"不知「{q.text}」"
  let ds := describeSources m s who q k src
  let n := s.para k
  (s!"「{nameOf m who}」{not}（自第 {n} 段，{h.ks.length} 个场景）。来源：{"；".intercalate ds}",
   unitCite m n ++ propCite q)

/-- 聚焦者豁免的前提核对。返回 (前缀单元数, 失败原因)。 -/
def immunityCheck (m : Model) (s : Scene) (f : Focal) : Option (String × Nat × List String) := do
  if f.mode != "internal" then none
  let who ← f.who
  let fi := entityIdx m who
  let K := (s.paras.filter (· ≤ f.hi)).length
  let sub : Narr := { s.narr with units := s.narr.units.take K }
  let unfaithful := (List.range K).filter fun j =>
    !(s.unit j).signs.isEmpty && !(s.unit j).witnesses.contains fi
  let backs := (List.range K).filter fun j => j + 1 < K && decide ((s.unit (j + 1)).tau < (s.unit j).tau)
  let priorMiss := sub.prior.filter fun x => !(sub.innate.contains (fi, x))
  let fails :=
    (unfaithful.map fun j => s!"第 {s.para j} 段向读者呈现了「{nameOf m who}」不在场的内容（聚焦忠实不成立）") ++
    (backs.map fun j => s!"第 {s.para (j + 1)} 段的场景时间早于第 {s.para j} 段（顺时不成立）") ++
    (if priorMiss.isEmpty then [] else [s!"读者有「{nameOf m who}」不具备的文本外知识（共享背景不成立）"])
  return (who, K, fails)

def analyzeSources (c : Ctx) : List Finding :=
  let m := c.model
  let naive := toScene m c.paras false
  let informed := toScene m c.paras true
  let hitsN := sceneIronies m naive
  let hitsI := sceneIronies m informed
  -- 与 A1（认识论模型）对照
  let em := toEModel m c.paras
  let a1 := ((detectIrony em).map fun (_, ci, pi) => (ci, pi)).eraseDups
  let mine := hitsN.map fun h => (h.c, h.p)
  let onlyA1 := a1.filter fun x => !(mine.contains x)
  let main := hitsN.map fun h =>
    let (msg, cites) := ironyLine m naive h
    { kind := "A7.source", msg, cites : Finding }
  let diff := onlyA1.map fun (ci, pi) =>
    let q := propAt m pi
    let k := (posOf naive.paras ((readerAtOf q).getD 0)).getD 0
    let wit := (naive.unit k).witnesses.contains ci
    { kind := "A7.model",
      msg := s!"两个模型判定不一：A1 认为「{nameOf m (entAt m ci)}」不知「{q.text}」，场景模型认为不构成信息差" ++
        (if wit then s!"——他亲历了读者获知此事的第 {naive.para k} 段。他的“不知”若成立，只能是不肯承认、或未及推断，不是信息不对称；请核对标注" else ""),
      cites := propCite q : Finding }
  let onlyScene := hitsN.filter fun h => !(a1.contains (h.c, h.p))
  let diff2 := onlyScene.map fun h =>
    let q := propAt m h.p
    { kind := "A7.model",
      msg := s!"两个模型判定不一：场景模型认为「{nameOf m (entAt m h.c)}」不知「{q.text}」（第 {naive.para (h.ks.headD 0)} 段起），A1 没有——A1 按段内位置比较，要求读者获知之后该人物还有标注事件；标注中缺少这样的事件（补标即可让两个模型一致）",
      cites := propCite q : Finding }
  let diff := diff ++ diff2
  -- 熟悉所本故事的读者
  let inf := hitsI.filterMap fun h =>
    let k := h.ks.headD 0
    let src := sourcesOf informed h.c h.p k
    if !src.inter then none else
    let who := entAt m h.c
    let q := propAt m h.p
    let before := (hitsN.find? fun g => g.c == h.c && g.p == h.p).map (fun g => naive.para (g.ks.headD 0))
    let change := match before with
      | some n => if n == informed.para k then "初读者亦然，但多了一个来源" else s!"初读者自第 {n} 段才有，熟悉者提前到第 {informed.para k} 段"
      | none => "初读者没有这一反讽"
    some { kind := "A7.intertext",
           msg := s!"对熟悉所本故事的读者：「{nameOf m who}」不知「{q.text}」（自第 {informed.para k} 段）——{change}。依据：{priorText m q}",
           cites := unitCite m (informed.para k) : Finding }
  -- 聚焦者豁免（两种读者分别核对）
  let imm := [(naive, "初读者"), (informed, "熟悉所本故事的读者")].flatMap fun (sc, reader) =>
    if reader != "初读者" && sc.narr.prior.isEmpty then [] else
    m.focal.filterMap fun f =>
    (immunityCheck m sc f).map fun (who, _, fails) =>
      if fails.isEmpty then
        { kind := "A7.immune",
          msg := s!"聚焦者豁免（{reader}）：第 1–{f.hi} 段内，「{nameOf m who}」不可能成为戏剧反讽的对象——对一切命题、一切位置成立，由定理 focalizer_immunity 推出（前提：聚焦忠实、顺时、共享背景，均已核对；并假定内聚焦中读者的推断即聚焦者的推断）" : Finding }
      else
        { kind := "A7.immune",
          msg := s!"聚焦者豁免不适用（{reader}）：第 1–{f.hi} 段的「{nameOf m who}」——{"；".intercalate (fails.take 3)}" : Finding }
  let summary :=
    let all := hitsN.map fun h => sourcesOf naive h.c h.p (h.ks.headD 0)
    let cnt (pr : Sources → Bool) := (all.filter pr).length
    { kind := "A7.summary",
      msg := s!"初读者：{hitsN.length} 处反讽，来源分布——感知 {cnt (!·.percept.isEmpty)}、时序 {cnt (!·.temporal.isEmpty)}、解释 {cnt (·.interp)}、互文 {cnt (·.inter)}（一处可有多个来源；定理保证每处至少一个）。熟悉所本故事的读者：{hitsI.length} 处" : Finding }
  [summary] ++ main ++ diff ++ inf ++ imm

def sceneAnalyzers : List Analyzer := [
  { id := "A7", title := "反讽来源（四源定理）", run := analyzeSources }
]

end LitCheck
