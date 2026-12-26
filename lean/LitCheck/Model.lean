/-
  故事模型：标注者（人或 LLM）给出的“原子事实”。
  内核不判断这些事实是否“读得对”，只验证：
  它们有原文为证（K1）、互相引用完整（K0）、按故事时间推演不矛盾（K2–K4）。
  所以每条标注在逻辑上都相当于 Lean 里的一条 axiom。
-/
import Lean.Data.Json
open Lean

namespace LitCheck

/-- 证据：第 para 段（1 起编号）中逐字出现的引文。 -/
structure Evidence where
  para : Nat
  quote : String
  deriving Repr, Inhabited, BEq

inductive EntityKind where
  | character | object | place | group | other
  deriving Repr, Inhabited, BEq

structure Entity where
  id : String
  name : String
  kind : EntityKind
  aliases : List String := []
  intro : Option Evidence := none
  deriving Repr, Inhabited

/-- 事件对世界状态的改变。 -/
inductive EffectKind where
  | dies | revives | movesTo | gets | loses | sets
  deriving Repr, Inhabited, BEq

structure Effect where
  kind : EffectKind
  entity : String
  target : Option String := none   -- moves_to 的地点；gets/loses 的物件
  attr : Option String := none     -- sets 的属性名
  value : Option String := none    -- sets 的属性值
  deriving Repr, Inhabited

/-- 文本在此处对状态的陈述；attr 为 alive / location / has 或任意属性名。 -/
structure Assertion where
  entity : String
  attr : String
  value : String
  deriving Repr, Inhabited

structure Event where
  id : String
  t : Nat                          -- 故事时间序（相等表示同时或不分先后）
  cite : Evidence                  -- JSON 键名为 "at"
  summary : String := ""
  actors : List String := []       -- 主动行事者：必须活着、且在场
  mentions : List String := []     -- 仅被提及：不检查生死
  place : Option String := none
  effects : List Effect := []
  asserts : List Assertion := []
  src : Option String := none      -- 来源：缺省 = 叙述者之声；否则为讲述者实体 id（如母亲讲述的往事）
  uses : List String := []         -- 行动者依之行事的命题（须有获知途径）
  reveals : List String := []      -- 在场者由此亲见的命题
  witnesses : List String := []    -- 额外的在场感知者（行动者与同处一地者自动计入）
  deriving Repr, Inhabited

/-- 时间间隔（统一折算成天）：after − before ∈ [minDays, maxDays]。 -/
structure Gap where
  minDays : Int := 0
  maxDays : Option Int := none
  label : String := ""
  deriving Repr, Inhabited

/-- 文本中的时间陈述：before 发生在 after 之前（如“十六年前”“后来”），可带间隔。 -/
structure Order where
  before : String
  after : String
  cite : Evidence
  gap : Option Gap := none
  src : Option String := none
  deriving Repr, Inhabited

/-- 伏笔与回收。open 给出“故意不回收”的理由。 -/
structure Setup where
  id : String
  cite : Evidence
  desc : String
  payoff : Option Evidence := none
  openReason : Option String := none
  deriving Repr, Inhabited

/-- 故事自己确立的世界规则（豁免），如“断头仍能行动”。必须有原文为证。 -/
structure Permit where
  id : String
  kind : String                    -- dead_can_act | teleport
  entities : List String := []     -- 空 = 适用于所有实体
  place : Option String := none    -- 只在该地点发生的事件中生效；空 = 不限地点
  cite : Evidence                  -- 规则在文中确立之处；只对此后（叙述顺序）的事件生效
  desc : String := ""
  src : Option String := none      -- 规则若只出自某人物之口，记其 id（台账中注明“仅凭其言”）
  deriving Repr, Inhabited

/-! ## v0.2：声音与认识论 -/

/-- 嵌入叙述者的可信度声明。可信者的转述进入“基础层”。 -/
structure Source where
  who : String
  trusted : Bool
  why : String := ""
  deriving Repr, Inhabited

/-- 互文本：本篇所本的故事（神话、史传、旧小说）。引文须逐字出现在 file 中（内核核对）。 -/
structure Intertext where
  id : String
  title : String
  file : String
  deriving Repr, Inhabited

/-- 对互文本的引用：熟悉所本故事的读者由此预知某命题。 -/
structure PriorRef where
  src : String
  quote : String
  deriving Repr, Inhabited

/-- 命题：关于故事世界的一个事实。真值由叙述者或可信来源确立，或文本不裁决（open）。 -/
structure PropDecl where
  id : String
  text : String
  about : List String := []
  truth : String := "open"          -- true | false | open
  basis : List Evidence := []       -- 确立真值之处
  inferred : Bool := false          -- 真值是读者推断（而非文本明言）
  holders : List String := []       -- 天然知情者
  readerAt : Option Evidence := none -- 读者最早能获知真值之处；缺省 = 依据中最早的一处
  when : Option String := none      -- 命题所关涉的事件（取其故事时间）
  prior : Option PriorRef := none   -- 熟悉所本故事的读者由何处预知；初读者不计
  deriving Repr, Inhabited

/-- 话语或心理：人物说出、想到、感到、看到的内容。 -/
structure Claim where
  id : String
  speaker : String                  -- JSON 键名为 "by"
  kind : String                     -- says | thinks | feels | perceives | writes | sings
  prop : Option String := none
  stance : String := "affirm"       -- affirm | deny | ask
  cite : Evidence                   -- JSON 键名为 "at"
  during : Option String := none    -- 发生于哪个事件之时（取其故事时间）
  t : Option Nat := none
  hearers : List String := []       -- JSON 键名为 "to"
  sincere : Option Bool := none
  note : String := ""
  deriving Repr, Inhabited

/-- 获知：某人在某时由某途径得知某命题。 -/
structure Learn where
  who : String
  prop : String
  how : String := "told"            -- witness | told | inferred | read
  during : Option String := none
  t : Option Nat := none
  cite : Evidence
  deriving Repr, Inhabited

/-- 聚焦段（Genette）：internal（内聚焦，须给 who）| external（外聚焦）| zero（零聚焦）。 -/
structure Focal where
  lo : Nat                          -- JSON "from"
  hi : Nat                          -- JSON "to"
  mode : String
  who : Option String := none
  deriving Repr, Inhabited

structure Model where
  title : String
  entities : List Entity := []
  events : List Event := []
  order : List Order := []
  setups : List Setup := []
  permits : List Permit := []
  sources : List Source := []
  props : List PropDecl := []
  claims : List Claim := []
  learns : List Learn := []
  focal : List Focal := []
  intertexts : List Intertext := []
  deriving Repr, Inhabited

/-! ## JSON 解析（手写，以便给出中文报错） -/

def getField (j : Json) (k : String) : Option Json :=
  match j.getObjVal? k with
  | .ok .null => none
  | .ok v => some v
  | .error _ => none

def reqStr (j : Json) (k ctx : String) : Except String String :=
  match getField j k with
  | some (.str s) => pure s
  | some _ => throw s!"{ctx}：字段 {k} 应为字符串"
  | none => throw s!"{ctx}：缺少字段 {k}"

def optStr (j : Json) (k ctx : String) : Except String (Option String) :=
  match getField j k with
  | some (.str s) => pure (some s)
  | some _ => throw s!"{ctx}：字段 {k} 应为字符串"
  | none => pure none

def reqNat (j : Json) (k ctx : String) : Except String Nat :=
  match getField j k with
  | some v =>
    match v.getNat? with
    | .ok n => pure n
    | .error _ => throw s!"{ctx}：字段 {k} 应为非负整数"
  | none => throw s!"{ctx}：缺少字段 {k}"

def arrField (j : Json) (k ctx : String) : Except String (List Json) :=
  match getField j k with
  | some (.arr a) => pure a.toList
  | some _ => throw s!"{ctx}：字段 {k} 应为数组"
  | none => pure []

def strList (j : Json) (k ctx : String) : Except String (List String) := do
  let xs ← arrField j k ctx
  xs.mapM fun x =>
    match x with
    | .str s => pure s
    | _ => throw s!"{ctx}：{k} 的元素应为字符串"

def parseEvidence (j : Json) (ctx : String) : Except String Evidence := do
  let para ← reqNat j "para" ctx
  let quote ← reqStr j "quote" ctx
  return { para, quote }

def reqEvidence (j : Json) (k ctx : String) : Except String Evidence :=
  match getField j k with
  | some v => parseEvidence v s!"{ctx}.{k}"
  | none => throw s!"{ctx}：缺少字段 {k}"

def optEvidence (j : Json) (k ctx : String) : Except String (Option Evidence) :=
  match getField j k with
  | some v => some <$> parseEvidence v s!"{ctx}.{k}"
  | none => pure none

def parseKind (s ctx : String) : Except String EntityKind :=
  match s with
  | "character" => pure .character
  | "object" => pure .object
  | "place" => pure .place
  | "group" => pure .group
  | "other" => pure .other
  | _ => throw s!"{ctx}：未知的实体类型 {s}（应为 character/object/place/group/other）"

def parseEffectKind (s ctx : String) : Except String EffectKind :=
  match s with
  | "dies" => pure .dies
  | "revives" => pure .revives
  | "moves_to" => pure .movesTo
  | "gets" => pure .gets
  | "loses" => pure .loses
  | "sets" => pure .sets
  | _ => throw s!"{ctx}：未知的效果类型 {s}（应为 dies/revives/moves_to/gets/loses/sets）"

def parseEntity (j : Json) : Except String Entity := do
  let id ← reqStr j "id" "entity"
  let ctx := s!"实体 {id}"
  let name ← reqStr j "name" ctx
  let kind ← parseKind (← reqStr j "kind" ctx) ctx
  let aliases ← strList j "aliases" ctx
  let intro ← optEvidence j "intro" ctx
  return { id, name, kind, aliases, intro }

def parseEffect (j : Json) (ctx : String) : Except String Effect := do
  let kind ← parseEffectKind (← reqStr j "kind" ctx) ctx
  let entity ← reqStr j "entity" ctx
  let target ← optStr j "target" ctx
  let attr ← optStr j "attr" ctx
  let value ← optStr j "value" ctx
  return { kind, entity, target, attr, value }

def parseAssertion (j : Json) (ctx : String) : Except String Assertion := do
  let entity ← reqStr j "entity" ctx
  let attr ← reqStr j "attr" ctx
  let value ← reqStr j "value" ctx
  return { entity, attr, value }

def parseEvent (j : Json) : Except String Event := do
  let id ← reqStr j "id" "event"
  let ctx := s!"事件 {id}"
  let t ← reqNat j "t" ctx
  let cite ← reqEvidence j "at" ctx
  let summary := (← optStr j "summary" ctx).getD ""
  let actors ← strList j "actors" ctx
  let mentions ← strList j "mentions" ctx
  let place ← optStr j "place" ctx
  let effects ← (← arrField j "effects" ctx).mapM (parseEffect · s!"{ctx}.effects")
  let asserts ← (← arrField j "asserts" ctx).mapM (parseAssertion · s!"{ctx}.asserts")
  let src ← optStr j "src" ctx
  let uses ← strList j "uses" ctx
  let reveals ← strList j "reveals" ctx
  let witnesses ← strList j "witnesses" ctx
  return { id, t, cite, summary, actors, mentions, place, effects, asserts, src, uses, reveals, witnesses }

def optNat (j : Json) (k ctx : String) : Except String (Option Nat) :=
  match getField j k with
  | some v =>
    match v.getNat? with
    | .ok n => pure (some n)
    | .error _ => throw s!"{ctx}：字段 {k} 应为非负整数"
  | none => pure none

def unitDays (u ctx : String) : Except String Nat :=
  match u with
  | "year" => pure 365
  | "month" => pure 30
  | "week" => pure 7
  | "day" => pure 1
  | _ => throw s!"{ctx}：未知的时间单位 {u}（应为 year/month/week/day）"

def parseGap (j : Json) (ctx : String) : Except String Gap := do
  let u := (← optStr j "unit" ctx).getD "day"
  let d ← unitDays u ctx
  let mn ← optNat j "min" ctx
  let mx ← optNat j "max" ctx
  let label := s!"{mn.getD 0}–{(mx.map toString).getD "∞"} {u}"
  return { minDays := Int.ofNat (mn.getD 0 * d), maxDays := mx.map (fun x => Int.ofNat (x * d)), label }

def parseOrder (j : Json) : Except String Order := do
  let before ← reqStr j "before" "order"
  let after ← reqStr j "after" "order"
  let ctx := s!"时间陈述 {before}→{after}"
  let cite ← reqEvidence j "at" ctx
  let gap ← match getField j "gap" with
    | some g => some <$> parseGap g s!"{ctx}.gap"
    | none => pure none
  let src ← optStr j "src" ctx
  return { before, after, cite, gap, src }

def parseSetup (j : Json) : Except String Setup := do
  let id ← reqStr j "id" "setup"
  let ctx := s!"伏笔 {id}"
  let cite ← reqEvidence j "at" ctx
  let desc ← reqStr j "desc" ctx
  let payoff ← optEvidence j "payoff" ctx
  let openReason ← optStr j "open" ctx
  return { id, cite, desc, payoff, openReason }

def parsePermit (j : Json) : Except String Permit := do
  let id ← reqStr j "id" "permit"
  let ctx := s!"豁免 {id}"
  let kind ← reqStr j "kind" ctx
  let entities ← strList j "entities" ctx
  let place ← optStr j "place" ctx
  let cite ← reqEvidence j "at" ctx
  let desc := (← optStr j "desc" ctx).getD ""
  let src ← optStr j "src" ctx
  return { id, kind, entities, place, cite, desc, src }

def optBool (j : Json) (k ctx : String) : Except String (Option Bool) :=
  match getField j k with
  | some (.bool b) => pure (some b)
  | some _ => throw s!"{ctx}：字段 {k} 应为 true/false"
  | none => pure none

def evList (j : Json) (k ctx : String) : Except String (List Evidence) := do
  (← arrField j k ctx).mapM (parseEvidence · s!"{ctx}.{k}")

def oneOf (v : String) (ok : List String) (what ctx : String) : Except String String :=
  if ok.contains v then pure v
  else throw s!"{ctx}：{what} 应为 {"/".intercalate ok}，而不是 {v}"

def parseSource (j : Json) : Except String Source := do
  let who ← reqStr j "who" "source"
  let ctx := s!"来源 {who}"
  let trusted := (← optBool j "trusted" ctx).getD false
  let why := (← optStr j "why" ctx).getD ""
  return { who, trusted, why }

def parseProp (j : Json) : Except String PropDecl := do
  let id ← reqStr j "id" "prop"
  let ctx := s!"命题 {id}"
  let text ← reqStr j "text" ctx
  let about ← strList j "about" ctx
  let truth ← oneOf ((← optStr j "truth" ctx).getD "open") ["true", "false", "open"] "truth" ctx
  let basis ← evList j "basis" ctx
  let inferred := (← optBool j "inferred" ctx).getD false
  let holders ← strList j "holders" ctx
  let readerAt ← optEvidence j "reader_at" ctx
  let when ← optStr j "when" ctx
  let prior ← match getField j "prior" with
    | none => pure none
    | some o => do
      let src ← reqStr o "src" s!"{ctx} 的 prior"
      let quote ← reqStr o "quote" s!"{ctx} 的 prior"
      pure (some { src, quote : PriorRef })
  return { id, text, about, truth, basis, inferred, holders, readerAt, when, prior }

def parseIntertext (j : Json) : Except String Intertext := do
  let id ← reqStr j "id" "intertext"
  let title ← reqStr j "title" s!"互文本 {id}"
  let file ← reqStr j "file" s!"互文本 {id}"
  return { id, title, file }

def parseClaim (j : Json) : Except String Claim := do
  let id ← reqStr j "id" "claim"
  let ctx := s!"话语 {id}"
  let speaker ← reqStr j "by" ctx
  let kind ← oneOf (← reqStr j "kind" ctx) ["says", "thinks", "feels", "perceives", "writes", "sings"] "kind" ctx
  let prop ← optStr j "prop" ctx
  let stance ← oneOf ((← optStr j "stance" ctx).getD "affirm") ["affirm", "deny", "ask"] "stance" ctx
  let cite ← reqEvidence j "at" ctx
  let during ← optStr j "during" ctx
  let t ← optNat j "t" ctx
  let hearers ← strList j "to" ctx
  let sincere ← optBool j "sincere" ctx
  let note := (← optStr j "note" ctx).getD ""
  return { id, speaker, kind, prop, stance, cite, during, t, hearers, sincere, note }

def parseLearn (j : Json) : Except String Learn := do
  let who ← reqStr j "who" "learn"
  let prop ← reqStr j "prop" s!"获知 {who}"
  let ctx := s!"获知 {who}/{prop}"
  let how ← oneOf ((← optStr j "how" ctx).getD "told") ["witness", "told", "inferred", "read"] "how" ctx
  let during ← optStr j "during" ctx
  let t ← optNat j "t" ctx
  let cite ← reqEvidence j "at" ctx
  return { who, prop, how, during, t, cite }

def parseFocal (j : Json) : Except String Focal := do
  let lo ← reqNat j "from" "focal"
  let hi ← reqNat j "to" "focal"
  let ctx := s!"聚焦段 {lo}–{hi}"
  let mode ← oneOf (← reqStr j "mode" ctx) ["internal", "external", "zero"] "mode" ctx
  let who ← optStr j "who" ctx
  if mode == "internal" && who.isNone then throw s!"{ctx}：内聚焦须给出 who"
  return { lo, hi, mode, who }

def parseModel (j : Json) : Except String Model := do
  let title ← reqStr j "title" "model"
  let entities ← (← arrField j "entities" "model").mapM parseEntity
  let events ← (← arrField j "events" "model").mapM parseEvent
  let order ← (← arrField j "order" "model").mapM parseOrder
  let setups ← (← arrField j "setups" "model").mapM parseSetup
  let permits ← (← arrField j "permits" "model").mapM parsePermit
  let sources ← (← arrField j "sources" "model").mapM parseSource
  let props ← (← arrField j "props" "model").mapM parseProp
  let claims ← (← arrField j "claims" "model").mapM parseClaim
  let learns ← (← arrField j "learns" "model").mapM parseLearn
  let focal ← (← arrField j "focal" "model").mapM parseFocal
  let intertexts ← (← arrField j "intertexts" "model").mapM parseIntertext
  return { title, entities, events, order, setups, permits, sources, props, claims, learns, focal, intertexts }

end LitCheck
