/-
  报告：违规清单 + 叙事手法实例 + “前提账本”（本结论依赖、但机器无法验证的前提）。
-/
import LitCheck.Narratology
open Lean

namespace LitCheck

def isErr (v : Violation) : Bool := v.severity == .error

def flat (s : String) : String := String.ofList (s.toList.map fun ch => if ch == '\n' then '/' else ch)

def renderCites (cs : List Evidence) : List String :=
  cs.map fun ev => s!"        第 {ev.para} 段：「{flat ev.quote}」"

def renderViolation (v : Violation) : String :=
  let tag := if isErr v then "[错误]" else "[警告]"
  "\n".intercalate (s!"  {tag} {v.rule}  {v.msg}" :: renderCites v.cites)

def renderFinding (f : Finding) : String :=
  "\n".intercalate (s!"  · {f.msg}" :: renderCites (f.cites.take 2))

def countFacts (m : Model) : Nat :=
  m.entities.length + m.events.length +
  (m.events.map fun e => e.effects.length + e.asserts.length).foldl (· + ·) 0 +
  m.order.length + m.setups.length + m.permits.length +
  m.props.length + m.claims.length + m.learns.length + m.focal.length + m.sources.length

def voiceLabel (paras : Array String) (ev : Evidence) : String :=
  match depthOf paras ev with
  | some 0 => "叙述者之声"
  | some 1 => "引语内"
  | some _ => "引语中的引语"
  | none => "?"

def renderAxioms (c : Ctx) : String :=
  let m := c.model
  let effects := (m.events.map (·.effects.length)).foldl (· + ·) 0
  let asserts := (m.events.map (·.asserts.length)).foldl (· + ·) 0
  let head := s!"  · 标注事实 {countFacts m} 条：实体 {m.entities.length}、事件 {m.events.length}（效果 {effects}、断言 {asserts}）、时间陈述 {m.order.length}、伏笔 {m.setups.length}、世界规则 {m.permits.length}、命题 {m.props.length}、话语/心理 {m.claims.length}、获知 {m.learns.length}、聚焦段 {m.focal.length}"
  let srcs := m.sources.map fun s =>
    s!"  · 来源声明：「{nameOf m s.who}」{if s.trusted then "可信（其转述进入基础层）" else "不可信"}——{s.why}"
  let permits := m.permits.map fun p =>
    let ents := if p.entities.isEmpty then "全体" else "、".intercalate (p.entities.map (nameOf m))
    let scope := match p.place with
      | some pl => s!"，限于「{nameOf m pl}」"
      | none => ""
    let by_ := match p.src with
      | some w => s!"（仅凭「{nameOf m w}」之言）"
      | none => ""
    s!"  · 世界规则 {p.id} [{p.kind}] {ents}{scope}：{p.desc}（第 {p.cite.para} 段确立{by_}：「{flat p.cite.quote}」）"
  let props := m.props.filterMap fun q =>
    if q.truth == "open" then none else
    let basis := ", ".intercalate (q.basis.map fun ev => s!"第 {ev.para} 段·{voiceLabel c.paras ev}")
    let inf := if q.inferred then "【读者推断】" else ""
    let tv := if q.truth == "true" then "真" else "假"
    some s!"  · 命题「{q.text}」为{tv}{inf}，依据：{basis}"
  let sincerity := m.claims.filterMap fun k =>
    k.sincere.bind fun s => if s then none else some s!"  · 判定为不真诚：{nameOf m k.speaker}第 {k.cite.para} 段「{short k.cite.quote 30}」"
  let focal := m.focal.map fun f => s!"  · 聚焦段 第 {f.lo}–{f.hi} 段：{modeName m f}"
  let opens := m.setups.filterMap fun s =>
    s.openReason.map fun r => s!"  · 声明为开放的伏笔 {s.id}「{s.desc}」：{r}"
  let priors := m.props.filterMap fun q =>
    q.prior.map fun r =>
      let title := ((m.intertexts.find? (·.id == r.src)).map (·.title)).getD r.src
      s!"  · 熟悉所本故事的读者预知「{q.text}」：{title}「{r.quote}」"
  "\n".intercalate (head :: srcs ++ permits ++ props ++ sincerity ++ focal ++ opens ++ priors)

def renderReport (c : Ctx) (results : List (Rule × List Violation))
    (findings : List (Analyzer × List Finding)) : String :=
  let m := c.model
  let all := results.flatMap (·.2)
  let nErr := (all.filter isErr).length
  let nWarn := all.length - nErr
  let (cov, total) := coverage c
  let pct := if total == 0 then 0 else cov * 100 / total
  let header := [
    s!"litcheck 0.2 ——《{m.title}》",
    s!"正文 {total} 段；标注覆盖 {cov} 段（{pct}%）",
    "",
    "一、检查（违规）"
  ]
  let sections := results.map fun (r, vs) =>
    let e := (vs.filter isErr).length
    let w := vs.length - e
    let status := if vs.isEmpty then "通过" else s!"{e} 错误 / {w} 警告"
    "\n".intercalate (s!"{r.id} {r.title}：{status}" :: vs.map renderViolation)
  let witness := match timelineWitness m with
    | some ws =>
      let fmt := fun (p : String × Int) =>
        let yrs := p.2 * 10 / 365
        s!"{p.1} 第 {p.2} 天（≈{yrs / 10}.{yrs % 10} 年）"
      ["", "K3 时间线见证（基础层：满足全部间隔约束的一组具体日期，最早事件为第 0 天；已由定理 satB_sound 核对）：", "  " ++ "；".intercalate (ws.map fmt)]
    | none => []
  let fsec := findings.map fun (a, fs) =>
    "\n".intercalate (s!"{a.id} {a.title}：{fs.length} 项" :: fs.map renderFinding)
  let verdict :=
    if nErr == 0 then
      s!"结论：在下列前提下，未发现情节漏洞或认知矛盾（警告 {nWarn} 条）。这说明标注自洽、每条都有原文为证；不说明标注完整，也不评价文学质量。"
    else s!"结论：发现 {nErr} 处错误、{nWarn} 处警告。"
  "\n".intercalate (header ++ sections ++ witness ++
    ["", "二、叙事手法（满足形式定义的实例；定义与判定程序的等价性已在 LitCheck/Theory 中证明）"] ++ fsec ++
    ["", "三、本结论依赖的前提（相当于 Lean 的 axiom，内核不验证其真假）：", renderAxioms c, "", verdict])

def evidenceJson (ev : Evidence) : Json :=
  Json.mkObj [("para", toJson ev.para), ("quote", Json.str ev.quote)]

def reportJson (c : Ctx) (results : List (Rule × List Violation))
    (findings : List (Analyzer × List Finding)) : Json :=
  let all := results.flatMap (·.2)
  let (cov, total) := coverage c
  Json.mkObj [
    ("title", Json.str c.model.title),
    ("paragraphs", toJson total),
    ("covered", toJson cov),
    ("errors", toJson (all.filter isErr).length),
    ("warnings", toJson (all.filter (!isErr ·)).length),
    ("facts", toJson (countFacts c.model)),
    ("violations", Json.arr (all.map fun v => Json.mkObj [
      ("rule", Json.str v.rule),
      ("severity", Json.str (if isErr v then "error" else "warning")),
      ("msg", Json.str v.msg),
      ("cites", Json.arr (v.cites.map evidenceJson).toArray)
    ]).toArray),
    ("findings", Json.arr ((findings.flatMap (·.2)).map fun f => Json.mkObj [
      ("kind", Json.str f.kind),
      ("msg", Json.str f.msg),
      ("cites", Json.arr (f.cites.map evidenceJson).toArray)
    ]).toArray)
  ]

end LitCheck
