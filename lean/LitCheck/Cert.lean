/-
  证书生成：把一部作品的检查结论写成 Lean 定理，交给 Lean 内核逐条检查。
  生成的文件只依赖 `LitCheck.Theory`（已证明的理论），不依赖本程序的其余部分：
  即使前端、求解器、报告代码全错，只要证书文件通过 `lake env lean`，其中的定理就成立（相对于标注）。
-/
import LitCheck.Narratology
import LitCheck.Scene

namespace LitCheck
open LitCheck.Theory

def leanStr (s : String) : String :=
  String.ofList (s.toList.filter (fun c => c != '\n' && c != '-' && c != '{' && c != '}'))

def reprLine {α : Type} [Repr α] (x : α) : String := (Std.Format.pretty (repr x) 100)

def sclaimLine (it : TItem) (m : Model) : String :=
  let c := it.sc.claim
  let hi := match c.hi with
    | some h => s!"some ({h})"
    | none => "none"
  let v := match it.sc.voice with
    | .narrator => ".narrator"
    | .trusted i => s!"(.trusted {i})"
    | .char i => s!"(.char {i})"
  let cite := match it.cite with
    | some ev => s!"第{ev.para}段「{leanStr (short ev.quote 24)}」"
    | none => ""
  let who := match it.src with
    | some w => s!"（{leanStr (nameOf m w)}之言）"
    | none => ""
  s!"  \{ claim := ⟨{c.before}, {c.after}, {c.lo}, {hi}⟩, voice := {v} },  -- {leanStr it.label}{who} {cite}"

def cycleLit (k : NegCycle) : String :=
  let es := ", ".intercalate (k.edges.map fun d => s!"⟨{d.u}, {d.v}, {d.w}⟩")
  s!"\{ start := {k.start}, edges := [{es}] }"

def intList (xs : List Int) : String := "[" ++ ", ".intercalate (xs.map fun x => s!"{x}") ++ "]"

/-- 时间线部分：叙述者层与基础层的一致/矛盾定理；必要时附归责定理。 -/
def timelineCert (m : Model) : List String :=
  if !hasGaps m then ["-- 本作品没有带间隔的时间陈述，略去时间线定理。"] else
  let nodes := gapNodes m
  let n := nodes.length
  let items := tItems m
  let plot := items.filter (·.src.isNone)
  let base := items.filter (inBase m ·.src)
  let nodeDoc := "  " ++ "，".intercalate (nodes.zipIdx.map fun (x, i) => s!"{i}={leanStr x}")
  let header := [
    "/-! ## 时间线",
    "  结点（事件与 t 分隔点）：",
    nodeDoc,
    "  每条约束：after − before ∈ [lo, hi]（天）。voice：narrator 叙述者；trusted i 可信嵌入叙述者；char i 其他人物。 -/",
    "def claims : List SClaim := ["] ++ (items.map (sclaimLine · m)) ++ ["]", ""]
  let plotThm : List String × Bool := match solveLayer n plot with
    | .sat xs _ => ([
        "/-- 叙述者之声的全部时间陈述可以同时成立（无情节漏洞）。 -/",
        s!"theorem plot_consistent : Consistent (plotLayer claims) :=",
        s!"  consistent_of_witness _ {intList xs} (by decide)", ""], true)
    | .unsat k _ => ([
        "/-- 情节漏洞：叙述者之声的时间陈述不可能同时成立。 -/",
        s!"theorem plot_hole : PlotHole claims :=",
        s!"  inconsistent_of_cycle _ {cycleLit k} (by decide)", ""], false)
    | .unknown => (["-- 求解器未给出证书"], false)
  let baseThm : List String := match solveLayer n base with
    | .sat xs _ => [
        "/-- 叙述者与可信嵌入叙述的全部时间陈述可以同时成立。 -/",
        s!"theorem base_consistent : Consistent (baseLayer claims) :=",
        s!"  consistent_of_witness _ {intList xs} (by decide)", ""]
    | .unsat k _ =>
      let core := [
        "/-- 叙述者与可信嵌入叙述的时间陈述不可能同时成立。 -/",
        s!"def conflict : NegCycle := {cycleLit k}",
        "theorem base_inconsistent : ¬ Consistent (baseLayer claims) :=",
        "  inconsistent_of_cycle _ conflict (by decide)", ""]
      if plotThm.2 then core ++ [
        "/-- 归责：叙述者层一致，所以矛盾证书中必有一条约束出自可信嵌入叙述（而非叙述者）。 -/",
        "theorem blame : ∃ d ∈ conflict.edges, ∃ s ∈ claims,",
        "    s.voice.isBase = true ∧ s.voice.isNarr = false ∧ d ∈ s.claim.encode :=",
        "  blame_source claims conflict (by decide) plot_consistent", ""]
      else core
    | .unknown => ["-- 求解器未给出证书"]
  header ++ plotThm.1 ++ baseThm

/-- 认识论部分：抽象模型字面量 + 各手法实例的定理。 -/
def epistemicCert (m : Model) (paras : Array String) (full : Bool) : List String :=
  let em := toEModel m paras
  let ents := "  实体：" ++ "，".intercalate (m.entities.zipIdx.map fun (e, i) => s!"{i}={leanStr e.name}")
  let props := m.props.zipIdx.map fun (q, i) => s!"  命题 {i}：{leanStr q.text}"
  let evs := "  事件：" ++ "，".intercalate (m.events.zipIdx.map fun (e, i) => s!"{i}={e.id}")
  let cls := "  话语：" ++ "，".intercalate (m.claims.zipIdx.map fun (k, i) => s!"{i}={k.id}")
  let header := ["/-! ## 叙事认识论", ents] ++ props ++ [evs, cls, "-/",
    "def M : EModel :=", reprLine em, ""]
  let irony := detectIrony em
  let groups := (irony.map fun (_, c, p) => (c, p)).eraseDups
  let ironyThms := groups.zipIdx.flatMap fun ((c, p), j) =>
    match irony.find? (fun (_, c', p') => c' == c && p' == p) with
    | some (i, _, _) =>
      let e := m.events[i]?.map (·.id) |>.getD ""
      let para := m.events[i]?.map (·.cite.para) |>.getD 0
      [s!"/-- 戏剧反讽（第 {para} 段，事件 {e}）：「{leanStr (nameOf m (entAt m c))}」不知「{leanStr (propAt m p).text}」，而读者已知。 -/",
       s!"theorem irony_{j + 1} : Irony M {i} {c} {p} := (ironyB_iff M {i} {c} {p}).mp (by decide)", ""]
    | none => []
  let ironyAll := if full then [
      "/-- 完备性：在此标注下，全篇的戏剧反讽实例恰好是下列这些（不多不少）。 -/",
      s!"theorem irony_exactly : detectIrony M = {reprLine irony} := by decide", ""] else []
  let leaks := detectLeaks em
  let leakThm := if leaks.isEmpty then [
      "/-- 全篇无越知：没有任何人物用到他无从得知的事（含世界规则中的超常知者）。 -/",
      "theorem no_leak : ∀ x, ¬ Leak M x := by",
      "  intro x h",
      "  have h2 := (mem_detectLeaks M x).mpr h",
      "  rw [show detectLeaks M = [] by decide] at h2",
      "  simp at h2", ""]
    else [s!"theorem leaks_exactly : detectLeaks M = {reprLine leaks} := by decide", ""]
  let paraThms := (List.range m.claims.length).filter (paralepsisB em ·) |>.flatMap fun k =>
    let cl := m.claims[k]?.map (fun c => s!"{leanStr (nameOf m c.speaker)}·第{c.cite.para}段") |>.getD ""
    [s!"/-- 越权（paralepsis）：{cl}。 -/",
     s!"theorem paralepsis_{k} : Paralepsis M {k} := (paralepsisB_iff M {k}).mp (by decide)", ""]
  let surThms := (List.range m.props.length).filter (surpriseB em ·) |>.flatMap fun p =>
    [s!"/-- 意外：「{leanStr (propAt m p).text}」——读者先被可信的声音误导，而后真值揭晓。 -/",
     s!"theorem surprise_{p} : Surprise M {p} := (surpriseB_iff M {p}).mp (by decide)", ""]
  let speakers := (m.claims.filter (isMental ·.kind)).map (·.speaker) |>.eraseDups
  let opThms := speakers.filter (fun s => opaqueB em (entityIdx m s)) |>.flatMap fun s =>
    let i := entityIdx m s
    [s!"/-- 不透明：叙述者对「{leanStr (nameOf m s)}」的一切内心表述都带揣测标记。 -/",
     s!"theorem opaque_{i} : Opaque M {i} := (opaqueB_iff M {i}).mp (by decide)", ""]
  header ++ ironyThms ++ ironyAll ++ leakThm ++ paraThms ++ surThms ++ opThms

/-- 场景模型部分：四源定理给出的反讽来源，以及聚焦者豁免定理在本篇上的应用。 -/
def sceneCert (m : Model) (paras : Array String) : List String :=
  let s := toScene m paras false
  let si := toScene m paras true
  let P := s.nProps
  let unitDoc := "  单元对应的段落：" ++ ", ".intercalate (s.paras.zipIdx.map fun (n, k) => s!"{k}=第{n}段")
  let header := [
    "/-! ## 场景模型与四源定理",
    unitDoc,
    s!"  符号 i（i < {P}）= 命题 i 的真值；{P} + i = 命题 i 的线索（读者由线索推出真值，人物默认不作此推断）。 -/",
    "def NZ : Calculus.Narr :=", reprLine s.narr, "",
    "def rulesZ : List (List Nat × Nat) := " ++ reprLine s.rules,
    "def RZ : Calculus.Capacity := Calculus.horn rulesZ",
    "def CZ : Nat → Calculus.Capacity := fun _ => Calculus.horn []", ""]
  let yn (b : Bool) : String := if b then "是" else "否"
  let neg (b : Bool) (t : String) : String := if b then t else s!"¬ {t}"
  let srcThms := (sceneIronies m s).zipIdx.flatMap fun (h, j) =>
    let k := h.ks.headD 0
    let src := sourcesOf s h.c h.p k
    let t := (s.unit k).tau
    let e0 := reprLine src.e0
    [s!"/-- 反讽来源（第 {s.para k} 段）：「{leanStr (nameOf m (entAt m h.c))}」不知「{leanStr (propAt m h.p).text}」。感知 {yn !src.percept.isEmpty}，时序 {yn !src.temporal.isEmpty}，解释 {yn src.interp}，互文 {yn src.inter}。 -/",
     s!"theorem source_{j + 1} : Calculus.Irony NZ RZ CZ {h.c} {h.p} {k} ∧",
     s!"    {neg (!src.percept.isEmpty) s!"Calculus.PerceptualOn NZ {e0} {k} {h.c} {t}"} ∧",
     s!"    {neg (!src.temporal.isEmpty) s!"Calculus.TemporalOn NZ {e0} {k} {h.c} {t}"} ∧",
     s!"    {neg src.interp s!"Calculus.InterpretiveOn CZ {e0} {h.c} {h.p}"} ∧",
     s!"    {neg src.inter s!"Calculus.IntertextualOn NZ {e0} {h.c} {t}"} := by decide", ""]
  -- 聚焦者豁免：对初读者成立的内聚焦段，直接引用定理；对熟悉所本故事的读者，给出失效的见证
  let immThms := m.focal.zipIdx.flatMap fun (f, j) =>
    match immunityCheck m s f with
    | some (who, K, []) =>
      let fi := entityIdx m who
      let base := [
        s!"/-- 聚焦者豁免（初读者）：第 1–{f.hi} 段内，「{leanStr (nameOf m who)}」对任何命题、在任何位置都不是戏剧反讽的对象。",
        "    不是逐条枚举，而是由 focalizer_immunity 推出；前提由内核对本篇逐条核对。 -/",
        s!"def NZf{j} : Calculus.Narr := \{ NZ with units := NZ.units.take {K} }",
        s!"def CZf{j} : Nat → Calculus.Capacity := fun c => if c = {fi} then RZ else Calculus.horn []",
        s!"theorem immune_{j} : ∀ p k, ¬ Calculus.Irony NZf{j} RZ CZf{j} {fi} p k :=",
        s!"  Calculus.focalizer_immunity NZf{j} RZ CZf{j} {fi}",
        "    (by show (Calculus.horn rulesZ).Mono; exact Calculus.horn_mono rulesZ)",
        "    (by decide) (by decide) (by decide)",
        "    (by show (Calculus.horn rulesZ).Covers (Calculus.horn rulesZ); exact Calculus.horn_covers_self rulesZ)", ""]
      -- 熟悉所本故事的读者：共享背景不成立，且确有对聚焦者的反讽
      let witness := (List.range K).findSome? fun k =>
        (List.range P).find? (fun p => decide (Calculus.Irony { si.narr with units := si.narr.units.take K } si.R
            (fun c => if c == fi then si.R else Calculus.horn []) fi p k)) |>.map (k, ·)
      let inf := match witness with
        | some (k, p) => [
            s!"/-- 边界：对熟悉所本故事的读者，共享背景不成立，豁免失效——第 {s.para k} 段，「{leanStr (nameOf m who)}」不知「{leanStr (propAt m p).text}」，读者已从所本故事得知。 -/",
            s!"def NZi{j} : Calculus.Narr := \{ NZf{j} with prior := {reprLine si.narr.prior} }",
            s!"theorem informed_breaks_{j} : ¬ Calculus.SharedPrior NZi{j} {fi} ∧ Calculus.Irony NZi{j} RZ CZf{j} {fi} {p} {k} := by decide", ""]
        | none => []
      base ++ inf
    | _ => []
  header ++ srcThms ++ immThms

/-- 生成文件中的全部定理名（用于在文末打印其公理依赖：只应出现 Lean 的三条标准公理，没有 sorry）。 -/
def theoremNames (lines : List String) : List String :=
  lines.filterMap fun l =>
    if l.startsWith "theorem " then
      ((l.drop 8).toString.splitOn " ").head?
    else none

def renderCert (m : Model) (paras : Array String) (full : Bool := true) : String :=
  let body := timelineCert m ++ epistemicCert m paras full ++ sceneCert m paras
  let axioms := (theoremNames body).map fun n => s!"#print axioms {n}"
  "\n".intercalate ([
    "/-",
    s!"  《{leanStr m.title}》的机器可检证书（litcheck cert 生成）。",
    "  检查：lake env lean <本文件>。每条定理都由 Lean 内核检查；它们相对于标注成立——",
    "  标注是公理：命题真值、获知途径、聚焦段、话语的真诚性等都是标注者的判断（见 check 报告的前提账本）。",
    "  本文件只依赖 LitCheck.Theory，不依赖前端与求解器。",
    "-/",
    "import LitCheck.Theory.Layers",
    "import LitCheck.Theory.Epistemic",
    "import LitCheck.Theory.IronyCalculus",
    "open LitCheck.Theory",
    "",
    "namespace LitCheckCert",
    ""] ++ body ++ ["", "-- 每条定理的公理依赖（应只有 propext / Classical.choice / Quot.sound）："] ++ axioms ++
    ["", "end LitCheckCert", ""])

end LitCheck
