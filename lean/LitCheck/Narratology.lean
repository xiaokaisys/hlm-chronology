/-
  叙事学层：把 JSON 标注翻译成 `Theory.EModel`，调用已证明正确的判定程序。
    规则（违规）：E1 认知可及性（越知）  E2 聚焦规约（越权 / 感知越界）
    分析（手法实例，不是错误）：
      A1 戏剧反讽及其结局（认知 / 死后认知 / 至死不知）
      A2 Sternberg 三种叙事兴趣：好奇（关于过去）、悬念（关于未来）、意外（误导后揭晓）；以及文本不裁决的争议
      A3 预言与意图的兑现
      A4 话语的真值状态：谎言、误信、以真话行骗
      A5 内心可及性地图（谁的内心被直述、谁只被揣测）
      A6 时序（Genette 的 order）：倒叙与嵌入叙述，及其距离（由时间约束推出的上下界）
-/
import LitCheck.Kernel
import LitCheck.Theory.Epistemic

namespace LitCheck
open LitCheck.Theory

structure Finding where
  kind : String
  msg : String
  cites : List Evidence := []
  deriving Inhabited

structure Analyzer where
  id : String
  title : String
  run : Ctx → List Finding

/-! ## 翻译：标注 → 抽象模型 -/

def propIdx (m : Model) (id : String) : Nat := indexOf (m.props.map (·.id)) id

def eventT (m : Model) (id : String) : Option Nat := (m.events.find? (·.id == id)).map (·.t)

/-- 叙述层的“此刻”：第 n 段及之前出现的叙述者事件中最大的故事时间。 -/
def nowAt (m : Model) (n : Nat) : Nat :=
  ((m.events.filter (fun e => e.src.isNone && e.cite.para ≤ n)).map (·.t)).foldl max 0

def timeOf (m : Model) (t : Option Nat) (during : Option String) (para : Nat) : Nat :=
  match t, during with
  | some x, _ => x
  | none, some ev => (eventT m ev).getD (nowAt m para)
  | none, none => nowAt m para

def claimT (m : Model) (k : Claim) : Nat := timeOf m k.t k.during k.cite.para
def learnT (m : Model) (l : Learn) : Nat := timeOf m l.t l.during l.cite.para

def isMental (kind : String) : Bool := kind == "thinks" || kind == "feels" || kind == "perceives"

def truthOf (s : String) : Truth :=
  match s with
  | "true" => .tt
  | "false" => .ff
  | _ => .undetermined

def readerAtOf (q : PropDecl) : Option Nat :=
  match q.readerAt with
  | some ev => some ev.para
  | none => if q.truth == "open" then none else (q.basis.map (·.para)).min?

/-- 文本位置 = 段号 × 10⁵ + 引文在段中的字符偏移。认识论模型只比较先后，所以段内也分得出先后
   （例如第 124 段里，王“探头去看”在前，“王的头就落在鼎里了”在后）。 -/
def posScale : Nat := 100000

def textPos (paras : Array String) (ev : Evidence) : Nat :=
  let off := if ev.para == 0 || ev.para > paras.size then 0 else
    (findIdxL (normChars ev.quote) (normChars paras[ev.para - 1]!)).getD 0
  ev.para * posScale + off

/-- 读者获知点（证据）：显式给出的 reader_at，否则为依据中文本位置最早的一处。 -/
def readerAtEv (paras : Array String) (q : PropDecl) : Option Evidence :=
  match q.readerAt with
  | some ev => some ev
  | none => if q.truth == "open" then none else
    (sortBy (fun a b => textPos paras a < textPos paras b) q.basis).head?

def segAt (m : Model) (n : Nat) : Option Focal :=
  m.focal.find? fun f => f.lo ≤ n && n ≤ f.hi

def credibleClaim (m : Model) (k : Claim) : Bool :=
  -- 可信来源，或内聚焦段中聚焦者本人
  isTrusted m k.speaker ||
  (match segAt m k.cite.para with
   | some f => f.mode == "internal" && f.who == some k.speaker
   | none => false)

def hedgeOf (paras : Array String) (ev : Evidence) : Option String :=
  if ev.para == 0 || ev.para > paras.size then none else hedgeIn paras[ev.para - 1]! ev.quote

/-- 每个事件发生时，与事件同处一地的实体（按基础层的位置推演）。 -/
def presenceList (m : Model) : List (String × List String) :=
  let evs := storyOrder (m.events.filter (inBase m ·.src))
  (evs.foldl (fun (acc : List (String × String) × List (String × List String)) e =>
    let (loc, out) := acc
    let here := match e.place with
      | some p => (loc.filter (·.2 == p)).map (·.1)
      | none => []
    let loc1 := match e.place with
      | some p => e.actors.foldl (fun l a => aset a p l) loc
      | none => loc
    let loc2 := e.effects.foldl (fun l f =>
      if f.kind == .movesTo then
        match f.target with
        | some p => aset f.entity p l
        | none => l
      else l) loc1
    let loc3 := e.asserts.foldl (fun l a => if a.attr == "location" then aset a.entity a.value l else l) loc2
    (loc3, (e.id, here) :: out)) ([], [])).2

def witnessesOf (_m : Model) (pres : List (String × List String)) (e : Event) : List String :=
  (e.actors ++ e.witnesses ++ (alookup e.id pres).getD []).eraseDups

def toEModel (m : Model) (paras : Array String) : EModel :=
  let ei := entityIdx m
  let pi := propIdx m
  let pres := presenceList m
  { props := m.props.map fun q =>
      { truth := truthOf q.truth, about := q.about.map ei, holders := q.holders.map ei,
        readerAt := (readerAtEv paras q).map (textPos paras), when := q.when.bind (eventT m) },
    events := m.events.map fun e =>
      { para := textPos paras e.cite, t := e.t, actors := e.actors.map ei,
        involved := (e.actors ++ e.mentions ++ e.place.toList).map ei,
        witnesses := (witnessesOf m pres e).map ei,
        uses := e.uses.map pi, reveals := e.reveals.map pi, narrated := e.src.isNone },
    claims := m.claims.map fun k =>
      { speaker := ei k.speaker, prop := k.prop.map pi,
        stance := (match k.stance with
          | "deny" => .deny
          | "ask" => .ask
          | _ => .affirm),
        mental := isMental k.kind, para := textPos paras k.cite, t := claimT m k,
        hearers := k.hearers.map ei, sincere := k.sincere,
        hedged := (hedgeOf paras k.cite).isSome, credible := credibleClaim m k },
    learns := m.learns.map fun l => { who := ei l.who, prop := pi l.prop, t := learnT m l },
    segs := m.focal.map fun f =>
      { lo := f.lo * posScale, hi := f.hi * posScale + (posScale - 1),
        mode := (match f.mode with
          | "internal" => .internal (ei (f.who.getD ""))
          | "external" => .external
          | _ => .zero) },
    knowers := ((m.permits.filter (·.kind == "knower")).flatMap (·.entities)).map ei }

def entAt (m : Model) (i : Nat) : String := (m.entities[i]?.map (·.id)).getD s!"#{i}"
def propAt (m : Model) (i : Nat) : PropDecl := m.props[i]?.getD { id := s!"#{i}", text := s!"#{i}" }

def short (s : String) (n : Nat := 40) : String :=
  let l := s.toList.filter (· != '\n')
  if l.length ≤ n then String.ofList l else String.ofList (l.take n) ++ "…"

/-! ## E1 认知可及性 -/

/-- 产生“用到 (c, p, t)”的出处：事件或话语。 -/
def useSites (m : Model) (c p : String) (t : Nat) : List (String × Evidence) :=
  (m.events.filter (fun e => e.t == t && e.actors.contains c && e.uses.contains p)).map (fun e => (s!"事件 {e.id}", e.cite)) ++
  (m.claims.filter (fun k => k.speaker == c && k.prop == some p && claimT m k == t)).map (fun k => (s!"话语 {k.id}", k.cite))

/-- c 在 t 之后最早经由哪条途径获知 p（获知、亲见、被告知）。 -/
def laterAccess (m : Model) (c p : String) (t : Nat) : Option Nat :=
  let pres := presenceList m
  let ts :=
    (m.learns.filter (fun l => l.who == c && l.prop == p)).map (learnT m) ++
    (m.events.filter (fun e => e.reveals.contains p && (witnessesOf m pres e).contains c)).map (·.t) ++
    (m.claims.filter (fun k => k.hearers.contains c && k.prop == some p && k.stance == "affirm")).map (claimT m)
  (ts.filter (· > t)).min?

def checkKnowledge (c : Ctx) : List Violation :=
  let m := c.model
  let em := toEModel m c.paras
  let leaks := (detectLeaks em).map fun (ci, pi, t) =>
    let who := entAt m ci
    let q := propAt m pi
    let sites := useSites m who q.id t
    let later := match laterAccess m who q.id t with
      | some t' => s!"（标注显示他到 t={t'} 才得知）"
      | none => ""
    mkErr "E1.leak"
      s!"越知：「{nameOf m who}」在 t={t} 用到了「{q.text}」，但此前没有任何获知途径（无人告知、未亲见、非天然知情者）{later}"
      (sites.map (·.2) ++ q.basis.take 1)
  -- 超常知者的规则须先确立、后使用
  let em0 := { em with knowers := [] }
  let retcon := (detectLeaks em0).flatMap fun (ci, pi, t) =>
    let who := entAt m ci
    let q := propAt m pi
    let rules := m.permits.filter fun p => p.kind == "knower" && p.entities.contains who
    if rules.isEmpty then [] else
    let sites := useSites m who q.id t
    let firstUse := (sites.map (·.2.para)).min?.getD 0
    if rules.any (·.cite.para ≤ firstUse) then [] else
    match rules.head? with
    | some r => [mkErr "E1.retcon"
        s!"「{nameOf m who}」在第 {firstUse} 段用到「{q.text}」，靠的是超常知者规则 {r.id}，但该规则到第 {r.cite.para} 段才确立"
        (sites.map (·.2) ++ [r.cite])]
    | none => []
  leaks ++ retcon

/-! ## E2 聚焦规约 -/

def modeName (m : Model) (f : Focal) : String :=
  match f.mode with
  | "internal" => s!"以「{nameOf m (f.who.getD "")}」为聚焦者的内聚焦"
  | "external" => "外聚焦"
  | _ => "零聚焦"

def kindName (k : String) : String :=
  match k with
  | "thinks" => "所想"
  | "feels" => "所感"
  | "perceives" => "所见所闻"
  | "says" => "所言"
  | _ => k

def checkFocal (c : Ctx) : List Violation :=
  let m := c.model
  let em := toEModel m c.paras
  let paras := (List.range m.claims.length).filterMap fun k =>
    if paralepsisB em k then
      match m.claims[k]?, (m.claims[k]?).bind (fun cl => segAt m cl.cite.para) with
      | some cl, some f =>
        let sent := (if cl.cite.para ≥ 1 && cl.cite.para ≤ c.paras.size then
            sentenceAround c.paras[cl.cite.para - 1]! cl.cite.quote else none).getD cl.cite.quote
        some (mkWarn "E2.paralepsis"
          s!"越权（paralepsis）：第 {cl.cite.para} 段处于{modeName m f}，却未加揣测地直述「{nameOf m cl.speaker}」{kindName cl.kind}：「{short sent 60}」" [cl.cite])
      | _, _ => none
    else none
  let percepts := (List.range m.events.length).filterMap fun i =>
    if perceptBreachB em i then
      match m.events[i]?, (m.events[i]?).bind (fun e => segAt m e.cite.para) with
      | some e, some f =>
        some (mkWarn "E2.percept"
          s!"感知越界：第 {e.cite.para} 段处于{modeName m f}，但叙述者叙述的事件 {e.id} 中聚焦者不在场" [e.cite])
      | _, _ => none
    else none
  -- 聚焦变异（Genette 的 alteration）：夹在同一聚焦者的两段内聚焦之间、只有一两段的“别的聚焦”，
  -- 不是聚焦的转换，而是对主导规约的短暂违反——越权本身。标注者若把越权的句子另立为聚焦段，
  -- 越权就被“解释掉”了；这条规则把它找回来。
  let segs := sortBy (fun a b => a.lo < b.lo) m.focal
  let alters := (List.range segs.length).filterMap fun i =>
    match segs[i - 1]?, segs[i]?, segs[i + 1]? with
    | some p, some s, some n =>
      if i ≥ 1 && p.mode == "internal" && n.mode == "internal" && p.who == n.who &&
         !(s.mode == "internal" && s.who == p.who) && s.hi + 1 - s.lo ≤ 2 then
        let cites := ((m.claims.filter (fun k => s.lo ≤ k.cite.para && k.cite.para ≤ s.hi)).map (·.cite) ++
          (m.events.filter (fun e => s.lo ≤ e.cite.para && e.cite.para ≤ s.hi)).map (·.cite)).take 2
        some (mkWarn "E2.alteration"
          s!"聚焦变异（alteration）：第 {s.lo}–{s.hi} 段被标为{modeName m s}，却夹在以「{nameOf m (p.who.getD "")}」为聚焦者的内聚焦之间，只有 {s.hi + 1 - s.lo} 段。按 Genette，这种短暂的越出不是聚焦转换，而是对主导规约的违反（越权）" cites)
      else none
    | _, _, _ => none
  paras ++ percepts ++ alters

def narratologyRules : List Rule := [
  { id := "E1", title := "认知可及性", check := checkKnowledge },
  { id := "E2", title := "聚焦规约", check := checkFocal }
]

/-! ## A1 戏剧反讽 -/

def deathT (m : Model) (who : String) : Option (Nat × Evidence) :=
  let evs := storyOrder (m.events.filter (inBase m ·.src))
  (evs.find? fun e =>
    e.effects.any (fun f => f.kind == .dies && f.entity == who) ||
    e.asserts.any (fun a => a.entity == who && a.attr == "alive" && a.value == "false")).map
    (fun e => (e.t, e.cite))

/-- 人物 c 在 t 之后获知 p 的最早时刻与出处。 -/
def accessAfter (m : Model) (em : EModel) (c p : String) (t : Nat) : Option (Nat × Evidence) :=
  let pres := presenceList m
  let cands :=
    (m.learns.filter (fun l => l.who == c && l.prop == p)).map (fun l => (learnT m l, l.cite)) ++
    (m.events.filter (fun e => e.reveals.contains p && (witnessesOf m pres e).contains c)).map (fun e => (e.t, e.cite)) ++
    (m.claims.filter (fun k => k.hearers.contains c && k.prop == some p && k.stance == "affirm")).map (fun k => (claimT m k, k.cite))
  let _ := em
  (sortBy (fun a b => a.1 < b.1) (cands.filter (·.1 > t))).head?

def analyzeIrony (c : Ctx) : List Finding :=
  let m := c.model
  let em := toEModel m c.paras
  let inst := detectIrony em
  let groups := (inst.map fun (_, ci, pi) => (ci, pi)).eraseDups
  groups.map fun (ci, pi) =>
    let who := entAt m ci
    let q := propAt m pi
    let evs := (inst.filter fun (_, c', p') => c' == ci && p' == pi).filterMap fun (i, _, _) => m.events[i]?
    let paras := evs.map (·.cite.para)
    let lo := paras.foldl min (paras.headD 0)
    let hi := paras.foldl max 0
    let lastT := (evs.map (·.t)).foldl max 0
    let ra := (readerAtOf q).getD 0
    let believesNot := m.claims.filter fun k =>
      k.speaker == who && k.prop == some q.id && k.stance == "deny"
    let strong := match believesNot.head? with
      | some k => s!"；且其信以为反（第 {k.cite.para} 段）"
      | none => ""
    let ending := match accessAfter m em who q.id lastT, deathT m who with
      | some (t', ev), some (dt, _) =>
        if t' > dt then s!"死后认知：第 {ev.para} 段（死于 t={dt}，认知于 t={t'}，依赖本篇世界规则）"
        else if t' == dt then s!"认知于死亡之际：第 {ev.para} 段"
        else s!"认知（anagnorisis）：第 {ev.para} 段"
      | some (_, ev), none => s!"认知（anagnorisis）：第 {ev.para} 段"
      | none, some (dt, dev) =>
        if lastT > dt then s!"至死不知，死后（借本篇世界规则行动时）仍不知（死于第 {dev.para} 段）"
        else s!"至死不知（t={dt}，第 {dev.para} 段）"
      | none, none => "始终不知"
    { kind := "A1.irony",
      msg := s!"戏剧反讽：「{nameOf m who}」不知「{q.text}」，读者自第 {ra} 段已知；跨第 {lo}–{hi} 段，{evs.length} 个事件（{", ".intercalate (evs.map (·.id))}）{strong}。结局：{ending}",
      cites := (evs.map (·.cite)).take 2 }

/-! ## A2 叙事兴趣（Sternberg）与未决争议 -/

def analyzeInterest (c : Ctx) : List Finding :=
  let m := c.model
  let em := toEModel m c.paras
  let gaps := m.props.zipIdx.filterMap fun (q, pi) =>
    match readerAtOf q with
    | none => none
    | some r =>
      let raising := sortBy (fun a b => a.cite.para < b.cite.para)
        (m.claims.filter fun k => k.prop == some q.id && k.cite.para < r)
      match raising.head? with
      | none => none
      | some k0 =>
        let kind := match (q.when.bind (eventT m)) with
          | some w => if w < claimT m k0 then "好奇（curiosity，关于过去）" else "悬念（suspense，关于未来）"
          | none => "信息缺口"
        let surprise := if surpriseB em pi then
            let ks := (List.range m.claims.length).filter (misleadsB em pi ·)
            let ps := ks.filterMap fun k => m.claims[k]?.map fun cl => s!"{nameOf m cl.speaker}·第 {cl.cite.para} 段"
            s!"；意外（surprise）：读者先被可信的声音误导（{"，".intercalate ps}）"
          else ""
        let basisCite := (q.basis.head?).toList
        some { kind := "A2.gap",
               msg := s!"{kind}：「{q.text}」由第 {k0.cite.para} 段提起，至第 {r} 段揭晓（相隔 {r - k0.cite.para} 段）{surprise}",
               cites := [k0.cite] ++ basisCite }
  let opens := m.props.filterMap fun q =>
    if q.truth != "open" then none else
    let ks := m.claims.filter (·.prop == some q.id)
    if ks.isEmpty then none else
    let aff := ks.filter (·.stance == "affirm")
    let den := ks.filter (·.stance == "deny")
    let who := fun (l : List Claim) => "、".intercalate ((l.map fun k => s!"{nameOf m k.speaker}（第 {k.cite.para} 段）").eraseDups)
    if !aff.isEmpty && !den.isEmpty then
      some { kind := "A2.contested", msg := s!"争议，文本不裁决：「{q.text}」——肯定：{who aff}；否定：{who den}", cites := ks.map (·.cite) }
    else
      some { kind := "A2.open", msg := s!"未证实的说法，文本不裁决：「{q.text}」——{who ks}", cites := ks.map (·.cite) }
  gaps ++ opens

/-! ## A3 预言与意图 -/

def analyzeProphecy (c : Ctx) : List Finding :=
  let m := c.model
  m.claims.filterMap fun k =>
    match k.prop with
    | none => none
    | some pid =>
      match m.props.find? (·.id == pid) with
      | none => none
      | some q =>
        match q.when.bind (eventT m) with
        | none => none
        | some w =>
          if w ≤ claimT m k || k.stance == "ask" then none else
          let status :=
            if q.truth == "open" then "悬而未决"
            else if (q.truth == "true") == (k.stance == "affirm") then "兑现"
            else "落空"
          let atS := match q.basis.head? with
            | some ev => s!"（第 {ev.para} 段）"
            | none => ""
          some { kind := "A3.prophecy",
                 msg := s!"{status}{atS}：{nameOf m k.speaker}在第 {k.cite.para} 段{if k.stance == "deny" then "否定" else "预言/意图"}「{q.text}」",
                 cites := [k.cite] ++ q.basis.take 1 }

/-! ## A4 话语的真值状态 -/

def analyzeTruth (c : Ctx) : List Finding :=
  let m := c.model
  m.claims.filterMap fun k =>
    match k.prop with
    | none => none
    | some pid =>
      match m.props.find? (·.id == pid) with
      | none => none
      | some q =>
        if q.truth == "open" || k.stance == "ask" then none else
        let future : Bool := match q.when.bind (eventT m) with
          | some w => decide (w > claimT m k)
          | none => false
        if future then none else
        let agree := (q.truth == "true") == (k.stance == "affirm")
        let label :=
          if agree then (if k.sincere == some false then some "以真话行骗" else none)
          else if k.sincere == some false then some "谎言"
          else if isMental k.kind then some "误信"
          else if k.sincere == some true then some "误信（真诚地说错）"
          else some "说错（未标真诚性：可能是误信，也可能是谎言）"
        label.map fun l =>
          { kind := "A4.truth",
            msg := s!"{l}：{nameOf m k.speaker}（第 {k.cite.para} 段）{if k.stance == "deny" then "否认" else "断言"}「{q.text}」，而故事中此命题为{if q.truth == "true" then "真" else "假"}",
            cites := [k.cite] ++ q.basis.take 1 }

/-! ## A5 内心可及性地图 -/

def analyzeInteriority (c : Ctx) : List Finding :=
  let m := c.model
  let em := toEModel m c.paras
  let speakers := (m.claims.map (·.speaker)).eraseDups
  speakers.filterMap fun s =>
    let all := m.claims.filter (·.speaker == s)
    let mind := all.filter (isMental ·.kind)
    let hedged := mind.filter fun k => (hedgeOf c.paras k.cite).isSome
    let marks := (hedged.filterMap fun k => hedgeOf c.paras k.cite).eraseDups
    if mind.isEmpty then
      some { kind := "A5.mind", msg := s!"「{nameOf m s}」：只闻其声（{all.length} 处话语），叙述从不进入其内心" }
    else
      let direct := mind.length - hedged.length
      let isOpaque := opaqueB em (entityIdx m s)
      let tag := if isOpaque then "【不透明：内心只以揣测给出】" else ""
      some { kind := "A5.mind",
             msg := s!"「{nameOf m s}」{tag}：内心表述 {mind.length} 处，直述 {direct}，揣测 {hedged.length}{if marks.isEmpty then "" else "（" ++ "、".intercalate marks ++ "）"}；话语 {all.length - mind.length} 处",
             cites := (hedged.map (·.cite)).take 2 }

/-! ## A6 时序：倒叙与嵌入叙述 -/

/-- 由时间约束推出的上界：x_b − x_a ≤ U（沿约束图的最短路；任一路径都是 `walk_bound` 意义下的证书）。 -/
def upperBound (n : Nat) (cs : List DC) (a b : Nat) : Option Int := Id.run do
  let mut dist : Array (Option Int) := (Array.replicate n none).set! a (some 0)
  for _ in [0:n] do
    let mut changed := false
    for e in cs do
      match dist[e.u]!, dist[e.v]! with
      | some du, some dv =>
        if du + e.w < dv then
          dist := dist.set! e.v (some (du + e.w))
          changed := true
      | some du, none =>
        dist := dist.set! e.v (some (du + e.w))
        changed := true
      | _, _ => pure ()
    if !changed then break
  return dist[b]!

def fmtDays (d : Int) : String :=
  if d.natAbs ≥ 365 then
    let y := d * 10 / 365
    s!"{y / 10}.{(y % 10).natAbs} 年"
  else if d.natAbs ≥ 30 then s!"{d / 30} 个月" else s!"{d} 天"

/-- 两事件故事时间之差的上下界（基础层约束推出）。 -/
def reachBounds (m : Model) (a b : String) : Option Int × Option Int :=
  let nodes := gapNodes m
  let items := (tItems m).filter (inBase m ·.src)
  let cs := encodeAll (items.map (·.sc.claim))
  let ia := indexOf nodes a
  let ib := indexOf nodes b
  let hi := upperBound nodes.length cs ia ib
  let lo := (upperBound nodes.length cs ib ia).map (fun x => -x)
  (lo, hi)

def analyzeOrder (c : Ctx) : List Finding :=
  let m := c.model
  -- 嵌入叙述：同一讲述者、来源非叙述者的事件，按段落连成块
  let emb := sortBy (fun a b => a.cite.para < b.cite.para) (m.events.filter (·.src.isSome))
  let blocks := emb.foldl (fun (acc : List (String × List Event)) e =>
    let w := e.src.getD ""
    match acc.reverse with
    | (w', es) :: rest =>
      if w' == w && es.any (fun x => x.cite.para + 12 ≥ e.cite.para) then
        (((w', es ++ [e]) :: rest).reverse)
      else acc ++ [(w, [e])]
    | [] => [(w, [e])]) []
  let embF := blocks.filterMap fun (w, es) =>
    let ps := es.map (·.cite.para)
    let lo := ps.foldl min (ps.headD 0)
    let hi := ps.foldl max 0
    let now := nowAt m lo
    let earliest := sortBy (fun a b => a.t < b.t) es
    match earliest.head? with
    | none => none
    | some e0 =>
      if e0.t ≥ now then none else
      let nowEv := (m.events.filter (fun e => e.src.isNone && e.t == now)).head?
      let reach := match nowEv with
        | some ne =>
          match reachBounds m e0.id ne.id with
          | (some l, some h) => s!"；距讲述时刻 {fmtDays l}–{fmtDays h}（由时间陈述推出的上下界）"
          | (some l, none) => s!"；距讲述时刻至少 {fmtDays l}"
          | _ => ""
        | none => ""
      some { kind := "A6.order",
             msg := s!"嵌入叙述（{nameOf m w}讲述）第 {lo}–{hi} 段：{es.length} 个事件，故事时间 t={e0.t}… 早于讲述时刻 t={now}{reach}",
             cites := [e0.cite] }
  -- 叙述者层的倒叙：按段落读下去，故事时间倒退
  let narr := sortBy (fun a b => a.cite.para < b.cite.para) (m.events.filter (·.src.isNone))
  let (_, anas) := narr.foldl (fun (acc : (Nat × Option Event) × List (Event × Nat)) e =>
    let ((mx, _), out) := acc
    if e.t < mx then ((mx, some e), out ++ [(e, mx)]) else ((e.t, some e), out)) ((0, none), [])
  let anaF := anas.map fun (e, mx) =>
    { kind := "A6.order",
      msg := s!"倒叙（analepsis）：第 {e.cite.para} 段叙述的事件 {e.id}（t={e.t}）早于此前已叙述到的 t={mx}",
      cites := [e.cite] }
  embF ++ anaF

def narratologyAnalyzers : List Analyzer := [
  { id := "A1", title := "戏剧反讽", run := analyzeIrony },
  { id := "A2", title := "叙事兴趣（好奇/悬念/意外）与未决争议", run := analyzeInterest },
  { id := "A3", title := "预言与意图的兑现", run := analyzeProphecy },
  { id := "A4", title := "话语的真值状态", run := analyzeTruth },
  { id := "A5", title := "内心可及性", run := analyzeInteriority },
  { id := "A6", title := "时序", run := analyzeOrder }
]

end LitCheck
