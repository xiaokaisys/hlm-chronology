/-
  内核：与风格无关的确定性检查。
    K0 引用完整性   K1 引文与声音   K2 状态一致性（分层）   K3 时间线（分层，定理担保）   K4 伏笔回收
  分层：叙述者之声 → 情节漏洞层；+ 可信嵌入叙述 → 基础层；+ 某人物的说法 → 人物层。
  只有叙述者层的矛盾才叫“情节漏洞”；人物层的矛盾说明“他说的与故事不符”（谎言、误信或作者疏漏）。
  风格/体裁插件实现同样的 `Rule` 接口，追加到 `allRules` 即可。
-/
import LitCheck.Model
import LitCheck.Text
import LitCheck.Theory.Layers

namespace LitCheck
open LitCheck.Theory

inductive Severity where
  | error | warning
  deriving BEq, Repr, Inhabited

structure Violation where
  rule : String
  severity : Severity
  msg : String
  cites : List Evidence := []
  deriving Inhabited

structure Ctx where
  model : Model
  paras : Array String
  /-- 互文本全文：(id, 正文)。 -/
  texts : List (String × String) := []

/-- 规则接口：内核规则和插件规则都是它。 -/
structure Rule where
  id : String
  title : String
  check : Ctx → List Violation

def mkErr (rule msg : String) (cites : List Evidence := []) : Violation :=
  { rule, severity := .error, msg, cites }

def mkWarn (rule msg : String) (cites : List Evidence := []) : Violation :=
  { rule, severity := .warning, msg, cites }

/-! ## 小工具 -/

def nameOf (m : Model) (id : String) : String :=
  match m.entities.find? (·.id == id) with
  | some e => e.name
  | none => id

def kindOf? (m : Model) (id : String) : Option EntityKind :=
  (m.entities.find? (·.id == id)).map (·.kind)

def isEntity (m : Model) (id : String) : Bool := m.entities.any (·.id == id)
def isEvent (m : Model) (id : String) : Bool := m.events.any (·.id == id)
def isProp (m : Model) (id : String) : Bool := m.props.any (·.id == id)

def propText (m : Model) (id : String) : String :=
  match m.props.find? (·.id == id) with
  | some p => p.text
  | none => id

/-- 列表中出现不止一次的元素（去重后）。 -/
def dupes (xs : List String) : List String :=
  (xs.foldl (fun (acc : List String × List String) x =>
    if acc.1.contains x then
      (acc.1, if acc.2.contains x then acc.2 else acc.2 ++ [x])
    else (x :: acc.1, acc.2)) ([], [])).2

def alookup {α : Type} (k : String) (l : List (String × α)) : Option α :=
  (l.find? (·.1 == k)).map (·.2)

def aset {α : Type} (k : String) (v : α) (l : List (String × α)) : List (String × α) :=
  (k, v) :: l.filter (·.1 != k)

def adel {α : Type} (k : String) (l : List (String × α)) : List (String × α) :=
  l.filter (·.1 != k)

/-- 稳定插入排序：t 相同的事件保持标注里的先后（即叙述顺序）。 -/
def insertBy {α : Type} (lt : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if lt x y then x :: y :: ys else y :: insertBy lt x ys

def sortBy {α : Type} (lt : α → α → Bool) (xs : List α) : List α :=
  xs.foldl (fun acc x => insertBy lt x acc) []

def indexOf (xs : List String) (x : String) : Nat :=
  (xs.findIdx? (· == x)).getD 0

/-! ## 声音与来源 -/

def isTrusted (m : Model) (who : String) : Bool :=
  m.sources.any fun s => s.who == who && s.trusted

/-- 来源属于基础层：叙述者，或声明为可信的嵌入叙述者。 -/
def inBase (m : Model) (src : Option String) : Bool :=
  match src with
  | none => true
  | some w => isTrusted m w

def srcName (m : Model) (src : Option String) : String :=
  match src with
  | none => "叙述者"
  | some w => nameOf m w

/-- 有事件或时间陈述出自其口、但未声明为可信的人物。 -/
def untrustedSpeakers (m : Model) : List String :=
  ((m.events.filterMap (·.src)) ++ (m.order.filterMap (·.src))).eraseDups.filter (!isTrusted m ·)

def entityIdx (m : Model) (id : String) : Nat := indexOf (m.entities.map (·.id)) id

def voiceOf (m : Model) (src : Option String) : Voice :=
  match src with
  | none => .narrator
  | some w => if isTrusted m w then .trusted (entityIdx m w) else .char (entityIdx m w)

def storyOrder (evs : List Event) : List Event :=
  sortBy (fun a b => a.t < b.t) evs

/-- 豁免 p 在类型、实体、地点上是否覆盖事件 e 中的实体 x（不看确立先后）。 -/
def permitCovers (p : Permit) (kind x : String) (e : Event) : Bool :=
  p.kind == kind && (p.entities.isEmpty || p.entities.contains x) &&
  (match p.place with
   | some pl => e.place == some pl
   | none => true)

/-- 有已确立（叙述上不晚于事件）的豁免 → 无违规；
    只有更晚才确立的豁免 → 报“倒补设定”；完全没有 → 报 `onNone`。 -/
def permitCheck (m : Model) (kind x : String) (e : Event) (onNone : List Violation) : List Violation :=
  let cands := m.permits.filter (permitCovers · kind x e)
  if cands.any (·.cite.para ≤ e.cite.para) then []
  else
    match cands.head? with
    | some p => [mkErr "K2.retcon"
        s!"事件 {e.id}（第 {e.cite.para} 段）用到的世界规则 {p.id} 到第 {p.cite.para} 段才确立" [e.cite, p.cite]]
    | none => onNone

def knownPermitKinds : List String := ["dead_can_act", "teleport", "knower"]

/-! ## K0 引用完整性 -/

def refErr (m : Model) (ctx id : String) (cites : List Evidence) : List Violation :=
  if isEntity m id then [] else [mkErr "K0.ref" s!"{ctx}引用了未声明的实体「{id}」" cites]

def propErr (m : Model) (ctx id : String) (cites : List Evidence) : List Violation :=
  if isProp m id then [] else [mkErr "K0.ref" s!"{ctx}引用了未声明的命题「{id}」" cites]

def eventErr (m : Model) (ctx id : String) (cites : List Evidence) : List Violation :=
  if isEvent m id then [] else [mkErr "K0.ref" s!"{ctx}引用了未声明的事件「{id}」" cites]

def kindWarn (m : Model) (ctx id : String) (ok : List EntityKind) (what : String)
    (cites : List Evidence) : List Violation :=
  match kindOf? m id with
  | some k => if ok.contains k then [] else [mkWarn "K0.kind" s!"{ctx}「{nameOf m id}」不是{what}" cites]
  | none => []

def checkEffectRefs (m : Model) (e : Event) (f : Effect) : List Violation :=
  let ctx := s!"事件 {e.id} 的效果"
  let base := refErr m ctx f.entity [e.cite]
  let extra : List Violation :=
    match f.kind with
    | .movesTo =>
      match f.target with
      | some p => refErr m ctx p [e.cite] ++ kindWarn m s!"{ctx}的目的地" p [.place] "地点" [e.cite]
      | none => [mkErr "K0.field" s!"事件 {e.id}：moves_to 缺少 target（地点）" [e.cite]]
    | .gets | .loses =>
      match f.target with
      | some o => refErr m ctx o [e.cite]
      | none => [mkErr "K0.field" s!"事件 {e.id}：gets/loses 缺少 target（物件）" [e.cite]]
    | .sets =>
      if f.attr.isNone || f.value.isNone then
        [mkErr "K0.field" s!"事件 {e.id}：sets 需要 attr 和 value" [e.cite]]
      else []
    | _ => []
  base ++ extra

def checkAssertRefs (m : Model) (e : Event) (a : Assertion) : List Violation :=
  let ctx := s!"事件 {e.id} 的断言"
  let base := refErr m ctx a.entity [e.cite]
  let extra : List Violation :=
    if a.attr == "location" || a.attr == "has" then refErr m s!"{ctx}的值" a.value [e.cite]
    else if a.attr == "alive" && !(a.value == "true" || a.value == "false") then
      [mkErr "K0.field" s!"事件 {e.id}：alive 的值应为 true 或 false" [e.cite]]
    else []
  base ++ extra

def checkEventRefs (m : Model) (e : Event) : List Violation :=
  let ctx := s!"事件 {e.id} "
  (e.actors ++ e.mentions ++ e.witnesses).flatMap (refErr m ctx · [e.cite]) ++
  e.actors.flatMap (kindWarn m s!"事件 {e.id} 的行动者" · [.character, .group] "人物或群体" [e.cite]) ++
  (match e.place with
   | some p => refErr m s!"事件 {e.id} 的地点" p [e.cite] ++ kindWarn m s!"事件 {e.id} 的地点" p [.place] "地点" [e.cite]
   | none => []) ++
  (match e.src with
   | some w => refErr m s!"事件 {e.id} 的来源" w [e.cite]
   | none => []) ++
  (e.uses ++ e.reveals).flatMap (propErr m ctx · [e.cite]) ++
  e.effects.flatMap (checkEffectRefs m e) ++
  e.asserts.flatMap (checkAssertRefs m e)

def checkRefs (c : Ctx) : List Violation :=
  let m := c.model
  let dup (what : String) (ids : List String) :=
    (dupes ids).map fun d => mkErr "K0.dup" s!"{what} id 重复：{d}"
  dup "实体" (m.entities.map (·.id)) ++
  dup "事件" (m.events.map (·.id)) ++
  dup "伏笔" (m.setups.map (·.id)) ++
  dup "豁免" (m.permits.map (·.id)) ++
  dup "命题" (m.props.map (·.id)) ++
  dup "话语" (m.claims.map (·.id)) ++
  m.events.flatMap (checkEventRefs m) ++
  m.order.flatMap (fun o =>
    eventErr m "时间陈述" o.before [o.cite] ++ eventErr m "时间陈述" o.after [o.cite] ++
    (match o.src with
     | some w => refErr m "时间陈述的来源" w [o.cite]
     | none => [])) ++
  m.permits.flatMap (fun p =>
    (if knownPermitKinds.contains p.kind then []
     else [mkWarn "K0.permit" s!"豁免 {p.id}：未知类型 {p.kind}（内核只认 {", ".intercalate knownPermitKinds}）" [p.cite]]) ++
    p.entities.flatMap (refErr m s!"豁免 {p.id} " · [p.cite]) ++
    (match p.place with
     | some pl => refErr m s!"豁免 {p.id} 的地点" pl [p.cite]
     | none => []) ++
    (match p.src with
     | some w => refErr m s!"豁免 {p.id} 的来源" w [p.cite]
     | none => [])) ++
  m.sources.flatMap (fun s => refErr m "来源声明" s.who []) ++
  m.props.flatMap (fun q =>
    let ctx := s!"命题 {q.id} "
    (q.about ++ q.holders).flatMap (refErr m ctx · q.basis) ++
    (match q.when with
     | some ev => eventErr m ctx ev q.basis
     | none => []) ++
    (if q.truth != "open" && q.basis.isEmpty && q.readerAt.isNone then
      [mkErr "K0.field" s!"命题 {q.id}：真值为 {q.truth}，但没有给出确立真值的依据（basis）"]
     else [])) ++
  m.claims.flatMap (fun k =>
    let ctx := s!"话语 {k.id} "
    refErr m ctx k.speaker [k.cite] ++ k.hearers.flatMap (refErr m ctx · [k.cite]) ++
    (match k.prop with
     | some p => propErr m ctx p [k.cite]
     | none => []) ++
    (match k.during with
     | some ev => eventErr m ctx ev [k.cite]
     | none => [])) ++
  m.learns.flatMap (fun l =>
    let ctx := s!"获知 {l.who}/{l.prop} "
    refErr m ctx l.who [l.cite] ++ propErr m ctx l.prop [l.cite] ++
    (match l.during with
     | some ev => eventErr m ctx ev [l.cite]
     | none => [])) ++
  m.focal.flatMap (fun f =>
    (match f.who with
     | some w => refErr m s!"聚焦段 {f.lo}–{f.hi} " w []
     | none => []) ++
    (if f.lo > f.hi || f.lo == 0 || f.hi > c.paras.size then
      [mkErr "K0.field" s!"聚焦段 {f.lo}–{f.hi} 的范围无效（全文 {c.paras.size} 段）"] else []))

/-! ## K1 引文与声音 -/

/-- 模型里所有带证据的地方。 -/
def allCites (m : Model) : List (String × Evidence) :=
  m.entities.filterMap (fun e => e.intro.map fun ev => (s!"实体「{e.name}」的引入", ev)) ++
  m.events.map (fun e => (s!"事件 {e.id}", e.cite)) ++
  m.order.map (fun o => (s!"时间陈述 {o.before}→{o.after}", o.cite)) ++
  m.setups.map (fun s => (s!"伏笔 {s.id}", s.cite)) ++
  m.setups.filterMap (fun s => s.payoff.map fun ev => (s!"伏笔 {s.id} 的回收", ev)) ++
  m.permits.map (fun p => (s!"豁免 {p.id}", p.cite)) ++
  m.props.flatMap (fun q => q.basis.map fun ev => (s!"命题 {q.id} 的依据", ev)) ++
  m.props.filterMap (fun q => q.readerAt.map fun ev => (s!"命题 {q.id} 的读者获知处", ev)) ++
  m.claims.map (fun k => (s!"话语 {k.id}", k.cite)) ++
  m.learns.map (fun l => (s!"获知 {l.who}/{l.prop}", l.cite))

def checkCite (paras : Array String) (label : String) (ev : Evidence) : List Violation :=
  if ev.quote.isEmpty then [mkErr "K1.empty" s!"{label}：引文为空" [ev]]
  else if ev.para == 0 || ev.para > paras.size then
    [mkErr "K1.range" s!"{label}：段号 {ev.para} 越界（全文共 {paras.size} 段）" [ev]]
  else if containsQuote paras[ev.para - 1]! ev.quote then
    if ev.quote.length < 4 then [mkWarn "K1.short" s!"{label}：引文不足 4 字，证据力弱" [ev]] else []
  else
    match findPara paras ev.quote with
    | some k => [mkErr "K1.para" s!"{label}：引文不在第 {ev.para} 段，实际在第 {k} 段" [ev]]
    | none => [mkErr "K1.missing" s!"{label}：原文中找不到这段引文" [ev]]

/-- 引文的引号深度（引文无效时为 none）。 -/
def depthOf (paras : Array String) (ev : Evidence) : Option Nat :=
  if ev.para == 0 || ev.para > paras.size then none else quoteDepth paras[ev.para - 1]! ev.quote

/-- 声音校验：标为“叙述者之声”的事实，引文不得落在引号之内。
    这条检查是机械的：它防止把人物的话当成故事事实（v0.1 的概念错误）。 -/
def checkVoice (c : Ctx) : List Violation :=
  let m := c.model
  let narr (label : String) (ev : Evidence) : List Violation :=
    match depthOf c.paras ev with
    | some d =>
      if d > 0 then [mkErr "K1.voice"
        s!"{label} 标为叙述者之声，但引文在引号之内（第 {d} 层引语）——这是人物的话，请用 src 标出说话人" [ev]]
      else []
    | none => []
  m.events.flatMap (fun e => if e.src.isNone then narr s!"事件 {e.id}" e.cite else []) ++
  m.order.flatMap (fun o => if o.src.isNone then narr s!"时间陈述 {o.before}→{o.after}" o.cite else []) ++
  m.permits.flatMap (fun p => if p.src.isNone then narr s!"世界规则 {p.id}" p.cite else [])

/-- 互文引用：所本故事中的引文须逐字出现在互文本里（忽略空白与换行）。 -/
def checkPrior (c : Ctx) : List Violation :=
  let strip := fun (s : String) => s.toList.filter (fun ch => !ch.isWhitespace)
  c.model.props.flatMap fun q =>
    match q.prior with
    | none => []
    | some r =>
      match c.model.intertexts.find? (·.id == r.src), alookup r.src c.texts with
      | none, _ => [mkErr "K1.prior" s!"命题 {q.id}：互文本「{r.src}」未声明（intertexts）"]
      | some it, none => [mkErr "K1.prior" s!"命题 {q.id}：读不到互文本「{it.title}」的文件 {it.file}"]
      | some it, some txt =>
        if (findIdxL (strip r.quote) (strip txt)).isSome then []
        else [mkErr "K1.prior" s!"命题 {q.id}：引文「{r.quote}」不在{it.title}中"]

/-- 完整性提示（只用于 lint）：带间隔的时间陈述分成了互不相连的几组时，组与组的相对位置只受 t 的先后约束。
    常见原因是漏标了“同一时刻”的锚点（“当夜”“同时”“一交子时”）。这条提示不涉及任何矛盾。 -/
def timeIslands (m : Model) : List Violation :=
  let edges := (m.order.filter (·.gap.isSome)).map fun o => (o.before, o.after)
  let nodes := (edges.flatMap fun (a, b) => [a, b]).eraseDups
  -- 朴素的连通分量：反复合并
  let comp := nodes.map fun x => (x, x)
  let rec settle (fuel : Nat) (cs : List (String × String)) : List (String × String) :=
    match fuel with
    | 0 => cs
    | f + 1 =>
      let cs' := edges.foldl (fun acc (a, b) =>
        let ra := (alookup a acc).getD a
        let rb := (alookup b acc).getD b
        let r := if ra < rb then ra else rb
        acc.map fun (x, y) => if y == ra || y == rb then (x, r) else (x, y)) cs
      if cs' == cs then cs else settle f cs'
  let cs := settle (nodes.length + 1) comp
  let roots := (cs.map (·.2)).eraseDups
  if roots.length ≤ 1 then [] else
  let groups := roots.map fun r => (cs.filter (·.2 == r)).map (·.1)
  [mkWarn "L.island"
    s!"带间隔的时间陈述分成了 {groups.length} 组互不相连：{"；".intercalate (groups.map fun g => "{" ++ ", ".intercalate g ++ "}")}。组与组之间的距离不受任何间隔约束；若文本交代了两组中的某两件事发生在同一时刻或相隔多久（“当夜”“同时”“次日”），请补一条时间陈述"]

def checkEvidence (c : Ctx) : List Violation :=
  (allCites c.model).flatMap (fun (label, ev) => checkCite c.paras label ev) ++ checkVoice c ++ checkPrior c

/-! ## K2 状态一致性：按故事时间推演世界状态 -/

structure AttrFact where
  entity : String
  attr : String
  value : String
  cite : Evidence

structure SimState where
  dead : List (String × Evidence) := []
  loc : List (String × (String × Evidence)) := []
  holder : List (String × (String × Evidence)) := []   -- 物件 → 持有者
  attrs : List AttrFact := []

def getAttr (l : List AttrFact) (e k : String) : Option AttrFact :=
  l.find? fun f => f.entity == e && f.attr == k

def setAttr (l : List AttrFact) (e k v : String) (c : Evidence) : List AttrFact :=
  { entity := e, attr := k, value := v, cite := c } :: l.filter fun f => !(f.entity == e && f.attr == k)

/-- 前置条件：行动者须活着；有地点时须在场或交代了移动。 -/
def preCheck (m : Model) (st : SimState) (e : Event) : List Violation :=
  let nm := nameOf m
  let deadActs := e.actors.flatMap fun a =>
    let revived := e.effects.any fun f => f.kind == .revives && f.entity == a
    match alookup a st.dead with
    | some dc =>
      if revived then []
      else permitCheck m "dead_can_act" a e
        [mkErr "K2.dead" s!"已死亡的「{nm a}」在事件 {e.id} 中行动" [e.cite, dc]]
    | none => []
  let jumps := match e.place with
    | some p => e.actors.flatMap fun a =>
        let moves := e.effects.any fun f => f.kind == .movesTo && f.entity == a
        match alookup a st.loc with
        | some (l, lc) =>
          if moves || l == p then []
          else permitCheck m "teleport" a e
            [mkWarn "K2.loc" s!"「{nm a}」上次在「{nm l}」，事件 {e.id} 未交代移动就出现在「{nm p}」" [e.cite, lc]]
        | none => []
    | none => []
  deadActs ++ jumps

/-- 事件发生后，在场者的位置更新为事件地点。 -/
def placeActors (st : SimState) (e : Event) : SimState :=
  match e.place with
  | some p => e.actors.foldl (fun s a =>
      if e.effects.any (fun f => f.kind == .movesTo && f.entity == a) then s
      else { s with loc := aset a (p, e.cite) s.loc }) st
  | none => st

def applyEffect (m : Model) (e : Event) (acc : SimState × List Violation) (f : Effect) :
    SimState × List Violation :=
  let (st, vs) := acc
  let nm := nameOf m
  match f.kind with
  | .dies =>
    let w := if (alookup f.entity st.dead).isSome
      then [mkWarn "K2.dies" s!"「{nm f.entity}」在事件 {e.id} 中再次死亡" [e.cite]] else []
    ({ st with dead := aset f.entity e.cite st.dead }, vs ++ w)
  | .revives =>
    let w := if (alookup f.entity st.dead).isNone
      then [mkWarn "K2.revive" s!"「{nm f.entity}」在事件 {e.id} 中复活，但此前并未死亡" [e.cite]] else []
    ({ st with dead := adel f.entity st.dead }, vs ++ w)
  | .movesTo =>
    match f.target with
    | some p => ({ st with loc := aset f.entity (p, e.cite) st.loc }, vs)
    | none => (st, vs)
  | .gets =>
    match f.target with
    | some o => ({ st with holder := aset o (f.entity, e.cite) st.holder }, vs)
    | none => (st, vs)
  | .loses =>
    match f.target with
    | some o =>
      let w := match alookup o st.holder with
        | some (h, hc) =>
          if h == f.entity then []
          else if h == "" then
            [mkWarn "K2.lose" s!"「{nm f.entity}」在事件 {e.id} 中失去「{nm o}」，但它早已不在任何人手中" [e.cite, hc]]
          else [mkErr "K2.lose" s!"「{nm f.entity}」在事件 {e.id} 中失去「{nm o}」，但它此时在「{nm h}」手中" [e.cite, hc]]
        | none => [mkWarn "K2.lose" s!"「{nm f.entity}」在事件 {e.id} 中失去「{nm o}」，此前未交代其持有" [e.cite]]
      -- 持有者记为空串 = 已失去（下落记录在案），之后再说“谁持有它”需先交代 gets
      ({ st with holder := aset o ("", e.cite) st.holder }, vs ++ w)
    | none => (st, vs)
  | .sets =>
    match f.attr, f.value with
    | some k, some v => ({ st with attrs := setAttr st.attrs f.entity k v e.cite }, vs)
    | _, _ => (st, vs)

/-- 断言：文本在事件发生后对状态的陈述，与推演结果比对。 -/
def applyAssert (m : Model) (e : Event) (acc : SimState × List Violation) (a : Assertion) :
    SimState × List Violation :=
  let (st, vs) := acc
  let nm := nameOf m
  match a.attr with
  | "alive" =>
    match alookup a.entity st.dead with
    | some dc =>
      if a.value == "true" then
        (st, vs ++ [mkErr "K2.assert" s!"事件 {e.id} 称「{nm a.entity}」活着，但其已在前文死亡" [e.cite, dc]])
      else (st, vs)
    | none =>
      if a.value == "false" then ({ st with dead := aset a.entity e.cite st.dead }, vs) else (st, vs)
  | "location" =>
    let w := match alookup a.entity st.loc with
      | some (l, lc) =>
        if l == a.value then []
        else permitCheck m "teleport" a.entity e
          [mkWarn "K2.loc" s!"事件 {e.id} 称「{nm a.entity}」在「{nm a.value}」，但其上次在「{nm l}」且未交代移动" [e.cite, lc]]
      | none => []
    ({ st with loc := aset a.entity (a.value, e.cite) st.loc }, vs ++ w)
  | "has" =>
    let w := match alookup a.value st.holder with
      | some (h, hc) =>
        if h == a.entity then []
        else if h == "" then
          [mkErr "K2.has" s!"事件 {e.id} 称「{nm a.entity}」持有「{nm a.value}」，但它已在前文失去，其间未交代重新得到" [e.cite, hc]]
        else [mkErr "K2.has" s!"事件 {e.id} 称「{nm a.entity}」持有「{nm a.value}」，但它此时在「{nm h}」手中" [e.cite, hc]]
      | none => []
    ({ st with holder := aset a.value (a.entity, e.cite) st.holder }, vs ++ w)
  | k =>
    match getAttr st.attrs a.entity k with
    | some fact =>
      if fact.value == a.value then (st, vs)
      else (st, vs ++ [mkErr "K2.attr"
        s!"设定矛盾：「{nm a.entity}」的「{k}」此前为「{fact.value}」，事件 {e.id} 中为「{a.value}」" [e.cite, fact.cite]])
    | none => ({ st with attrs := setAttr st.attrs a.entity k a.value e.cite }, vs)

def stepEvent (m : Model) (acc : SimState × List Violation) (e : Event) : SimState × List Violation :=
  let (st, vs) := acc
  let vs := vs ++ preCheck m st e
  let st := placeActors st e
  let acc := e.effects.foldl (applyEffect m e) (st, vs)
  e.asserts.foldl (applyAssert m e) acc

/-- 在给定的事件子集上推演。 -/
def simulate (m : Model) (evs : List Event) : List Violation :=
  ((storyOrder evs).foldl (stepEvent m) ({}, [])).2

def notIn (prev : List Violation) (v : Violation) : Bool := !prev.any (·.msg == v.msg)

/-- 分层推演：叙述者层的矛盾 = 情节漏洞；基础层新增的矛盾涉及可信转述；
    人物层新增的矛盾说明该人物的说法与故事事实冲突（不算情节漏洞）。 -/
def checkState (c : Ctx) : List Violation :=
  let m := c.model
  let plot := simulate m (m.events.filter (·.src.isNone))
  let base := simulate m (m.events.filter (inBase m ·.src))
  let baseOnly := (base.filter (notIn plot)).map fun v =>
    { v with msg := s!"〔涉及可信转述〕{v.msg}" }
  let charV := (untrustedSpeakers m).flatMap fun w =>
    let vs := simulate m (m.events.filter (fun e => inBase m e.src || e.src == some w))
    (vs.filter (notIn base)).map fun v =>
      { v with rule := "V.char", severity := .warning,
               msg := s!"〔{nameOf m w}的说法与故事事实冲突：人物说错/撒谎，或作者疏漏〕{v.msg}" }
  plot ++ baseOnly ++ charV

/-! ## K3 时间线 -/

/-- 反复删去“起点无入边”或“终点无出边”的边，剩下的就是环上的边。 -/
def cycleEdges (edges : List (String × String)) : List (String × String) :=
  let rec loop (fuel : Nat) (es : List (String × String)) : List (String × String) :=
    match fuel with
    | 0 => es
    | fuel + 1 =>
      let keep := es.filter fun (a, b) => es.any (fun e => e.2 == a) && es.any (fun e => e.1 == b)
      if keep.length == es.length then es else loop fuel keep
  loop (edges.length + 1) edges

/-! ### 时间间隔：差分约束，判定由 `LitCheck.Theory` 的定理担保
  每条陈述 a→b 带间隔 [lo, hi]（天）即 lo ≤ x_b − x_a ≤ hi；无间隔的先后陈述取 0 ≤ x_b − x_a。
  标注的故事时间序 t 也是约束：t 较小的事件不晚于 t 较大的事件（经由相邻两组之间的“分隔”结点）。 -/

def tGroups (m : Model) : List (Nat × List String) :=
  (sortBy (· < ·) (m.events.map (·.t)).eraseDups).map fun t =>
    (t, (m.events.filter (·.t == t)).map (·.id))

def gapNodes (m : Model) : List String :=
  let gs := tGroups m
  let barriers := (gs.zip gs.tail).map fun ((a, _), (b, _)) => s!"⟨t{a}|t{b}⟩"
  (m.events.map (·.id) ++ (m.order.flatMap fun o => [o.before, o.after]) ++ barriers).eraseDups

/-- 一条带来源的时间约束及其出处。 -/
structure TItem where
  sc : SClaim
  label : String
  cite : Option Evidence
  src : Option String

def tItems (m : Model) : List TItem :=
  let idx := indexOf (gapNodes m)
  let fromOrder := m.order.map fun o =>
    let (lo, hi) := match o.gap with
      | some g => (g.minDays, g.maxDays)
      | none => (0, none)
    let label := match o.gap with
      | some g => s!"{o.before}→{o.after} 间隔 {g.label}"
      | none => s!"{o.before} 早于 {o.after}"
    ({ sc := { claim := ⟨idx o.before, idx o.after, lo, hi⟩, voice := voiceOf m o.src },
       label, cite := some o.cite, src := o.src } : TItem)
  let gs := tGroups m
  let fromT := (gs.zip gs.tail).flatMap fun ((a, xs), (b, ys)) =>
    let bar := idx s!"⟨t{a}|t{b}⟩"
    let label := s!"t 标注：t={a} 的事件不晚于 t={b} 的事件"
    xs.map (fun e => ({ sc := { claim := ⟨idx e, bar, 0, none⟩, voice := .narrator },
                        label, cite := none, src := none } : TItem)) ++
    ys.map (fun f => ({ sc := { claim := ⟨bar, idx f, 0, none⟩, voice := .narrator },
                        label, cite := none, src := none } : TItem))
  fromOrder ++ fromT

def hasGaps (m : Model) : Bool := m.order.any (·.gap.isSome)

/-- 负权环中每条约束出自哪条陈述。 -/
def blameItems (items : List TItem) (k : NegCycle) : List TItem :=
  let hits := k.edges.filterMap fun d => items.find? fun it => it.sc.claim.encode.contains d
  hits.foldl (fun acc it => if acc.any (·.label == it.label) then acc else acc ++ [it]) []

/-- 在一层约束上求解；结论的类型携带证明（见 `Theory.decideSat`）。 -/
def solveLayer (n : Nat) (items : List TItem) : Verdict (encodeAll (items.map (·.sc.claim))) :=
  decideSat n (encodeAll (items.map (·.sc.claim)))

def describeItems (m : Model) (its : List TItem) : String :=
  "；".intercalate ((its.map fun it =>
    match it.src with
    | some w => s!"{it.label}（{nameOf m w}之言）"
    | none => it.label).eraseDups)

/-- 基础层的见证（各事件的日期，单位：天）。 -/
def baseWitness (m : Model) : Option (List Int) :=
  if !hasGaps m then none else
  let items := (tItems m).filter (inBase m ·.src)
  match solveLayer (gapNodes m).length items with
  | .sat xs _ => some xs
  | _ => none

/-- 时间线见证：文本时间陈述涉及的事件各得一个具体日期（最早者为第 0 天），按日期排序。 -/
def timelineWitness (m : Model) : Option (List (String × Int)) :=
  match baseWitness m with
  | none => none
  | some xs =>
    let nodes := gapNodes m
    let shown := (m.order.flatMap fun o => [o.before, o.after]).eraseDups
    let pairs := shown.map fun id => (id, xs.getD (indexOf nodes id) 0)
    let base := pairs.foldl (fun acc p => min acc p.2) 0
    some (sortBy (fun a b => a.2 < b.2) (pairs.map fun p => (p.1, p.2 - base)))

def checkGaps (m : Model) : List Violation :=
  if !hasGaps m then [] else
  let n := (gapNodes m).length
  let all := tItems m
  let plot := all.filter (·.src.isNone)
  let base := all.filter (inBase m ·.src)
  let internal := [mkErr "K3.internal" "内部错误：求解器未能给出可核对的证书"]
  match solveLayer n plot with
  | .unknown => internal
  | .unsat k _ =>
    let its := blameItems plot k
    [mkErr "K3.gap" s!"情节漏洞：叙述者自身的时间陈述无法同时成立（已证明）：{describeItems m its}" (its.filterMap (·.cite))]
  | .sat _ _ =>
    let baseV : List Violation := match solveLayer n base with
      | .unknown => internal
      | .unsat k _ =>
        -- 归责定理 `blame_source`：叙述者层一致，故证书中必有来自可信转述的陈述
        let its := blameItems base k
        let who := ((its.filterMap (·.src)).eraseDups.map (nameOf m))
        [mkErr "K3.gap" s!"时间间隔无法同时成立（已证明；矛盾必涉及可信转述：{"、".intercalate who}）：{describeItems m its}" (its.filterMap (·.cite))]
      | .sat _ _ => []
    let charV := if !baseV.isEmpty then [] else
      (untrustedSpeakers m).flatMap fun w =>
        let layer := all.filter (fun it => inBase m it.src || it.src == some w)
        match solveLayer n layer with
        | .unsat k _ =>
          let its := blameItems layer k
          [mkWarn "V.char" s!"〔{nameOf m w}的时间说法与故事不相容〕{describeItems m its}" (its.filterMap (·.cite))]
        | _ => []
    baseV ++ charV

def checkTimeline (c : Ctx) : List Violation :=
  let m := c.model
  let tOf (id : String) : Option Nat := (m.events.find? (·.id == id)).map (·.t)
  let mismatches := m.order.flatMap fun o =>
    match tOf o.before, tOf o.after with
    | some a, some b =>
      if a < b then []
      else [mkErr "K3.t" s!"文本称 {o.before} 早于 {o.after}，但标注的故事时间为 t={a} ≥ t={b}" [o.cite]]
    | _, _ => []
  let cyc := cycleEdges (m.order.map fun o => (o.before, o.after))
  let cycV := if cyc.isEmpty then [] else
    let desc := ", ".intercalate (cyc.map fun (a, b) => s!"{a}→{b}")
    let cites := (m.order.filter fun o => cyc.contains (o.before, o.after)).map (·.cite)
    [mkErr "K3.cycle" s!"时间陈述自相矛盾（成环）：{desc}" cites]
  -- 已有纯先后的环时，间隔检查必然也失败，不再重复报
  mismatches ++ cycV ++ (if cyc.isEmpty then checkGaps m else [])

/-! ## K4 伏笔回收 -/

def checkSetups (c : Ctx) : List Violation :=
  c.model.setups.flatMap fun s =>
    match s.payoff with
    | none => if s.openReason.isSome then [] else [mkWarn "K4.open" s!"伏笔 {s.id}「{s.desc}」未回收" [s.cite]]
    | some p =>
      if p.para < s.cite.para then [mkErr "K4.order" s!"伏笔 {s.id} 的回收出现在伏笔之前" [p, s.cite]] else []

/-! ## 注册表 -/

def kernelRules : List Rule := [
  { id := "K0", title := "引用完整性", check := checkRefs },
  { id := "K1", title := "引文与声音", check := checkEvidence },
  { id := "K2", title := "状态一致性（分层）", check := checkState },
  { id := "K3", title := "时间线（分层，定理担保）", check := checkTimeline },
  { id := "K4", title := "伏笔回收", check := checkSetups }
]

/-- 标注覆盖率：至少被一条证据引用的段落数 / 总段数。 -/
def coverage (c : Ctx) : Nat × Nat :=
  let ps := (allCites c.model).map (·.2.para) |>.filter (fun p => p ≥ 1 && p ≤ c.paras.size)
  (ps.eraseDups.length, c.paras.size)

end LitCheck
