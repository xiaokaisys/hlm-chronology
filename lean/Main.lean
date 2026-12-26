import LitCheck
open LitCheck Lean

def usage : String :=
  "用法：\n" ++
  "  litcheck paras <正文.txt>                         打印带编号的段落（标注时用这套编号）\n" ++
  "  litcheck check <正文.txt> <模型.json> [--out 报告.txt] [--json 报告.json]\n" ++
  "  litcheck cert  <正文.txt> <模型.json> --out 证书.lean [--fast]\n" ++
  "                 生成 Lean 定理文件；用 lake env lean 证书.lean 交给 Lean 内核检查\n" ++
  "  litcheck lint  <正文.txt> <模型.json>              只查引文与声音（K0/K1）与完整性提示\n" ++
  "  litcheck case  <正文.txt> <案卷.json> [--out 报告.txt] [--cert 证书.lean]\n" ++
  "                 证词逻辑：完全刻画、确定与不确定、各假说的最少否定数（附证书）\n" ++
  "  litcheck chronolint <正文目录> <标注目录> [--roster roster.json]\n" ++
  "                 年代学标注的格式、引文、回间衔接与召回提示（不给分析结论）\n" ++
  "  litcheck chrono <正文目录> <标注目录> [--roster r.json] [--queries q.json] [--title 题名]\n" ++
  "                 [--out 报告.txt] [--cert 证书.lean]   年代矛盾、最少错误数、必弃、取值范围（附证书）\n" ++
  "返回码：0 无错误；1 有错误；2 输入有误"

def readUtf8 (p : String) : IO String := do
  let s ← IO.FS.readFile p
  return String.ofList (s.toList.dropWhile (· == '\uFEFF'))

def optArg (args : List String) (name : String) : Option String :=
  match args with
  | a :: b :: rest => if a == name then some b else optArg (b :: rest) name
  | _ => none

def loadCtx (tp mp : String) : IO (Except String Ctx) := do
  let ps := paragraphs (← readUtf8 tp)
  let src ← readUtf8 mp
  match Json.parse src >>= parseModel with
  | .error e => return .error e
  | .ok m =>
    -- 互文本路径相对于模型文件所在目录
    let dir := (System.FilePath.mk mp).parent.getD "."
    let mut texts : List (String × String) := []
    for it in m.intertexts do
      let p := dir / it.file
      if ← p.pathExists then texts := texts ++ [(it.id, ← readUtf8 p.toString)]
    return .ok { model := m, paras := ps, texts }

/-- 读入年代学标注：标注目录里的 chNN.json，正文目录里的 NN.txt。 -/
def loadChron (td ad : String) (rest : List String) :
    IO (Except String (ChronoFile.Chron × List (Nat × Array String))) := do
  let rosterP := (optArg rest "--roster").getD (((System.FilePath.mk td).parent.getD ".") / "roster.json").toString
  let roster ← match Json.parse (← readUtf8 rosterP) >>= ChronoFile.parseRoster with
    | .ok r => pure r
    | .error e => return .error s!"roster {rosterP}：{e}"
  let ents ← (System.FilePath.mk ad).readDir
  let mut files : List (Nat × Json) := []
  for e in ents do
    let nm := e.fileName
    if nm.startsWith "ch" && nm.endsWith ".json" then
      let num := ((nm.drop 2).dropRight 5).toString
      match num.toNat? with
      | some ch =>
        match Json.parse (← readUtf8 e.path.toString) with
        | .ok j => files := files ++ [(ch, j)]
        | .error err => return .error s!"{nm}：JSON 解析失败：{err}"
      | none => pure ()
    else if nm == "links.json" then
      match Json.parse (← readUtf8 e.path.toString) with
      | .ok j => files := files ++ [(0, j)]
      | .error err => return .error s!"{nm}：JSON 解析失败：{err}"
  let sorted := files.mergeSort (fun a b => a.1 ≤ b.1)
  let mut texts : List (Nat × Array String) := []
  for (ch, _) in sorted.filter (·.1 != 0) do
    let tp := (System.FilePath.mk td) / s!"{ChronoFile.pad2 ch}.txt"
    if ← tp.pathExists then texts := texts ++ [(ch, paragraphs (← readUtf8 tp.toString))]
  match ChronoFile.parseChron sorted roster with
  | .ok c => return .ok (c, texts)
  | .error e => return .error e

def main (args : List String) : IO UInt32 := do
  match args with
  | "chronolint" :: td :: ad :: rest =>
    match ← loadChron td ad rest with
    | .error e =>
      IO.eprintln s!"标注解析失败：{e}"
      return 2
    | .ok (c, texts) =>
      let vs := ChronoFile.lintChron c texts
      let errs := vs.filter isErr
      IO.println s!"格式：通过（{c.chapters.length} 回、{c.anchors.size} 个锚点、{c.stmts.size} 条陈述）"
      IO.println s!"错误 {errs.length} 处，提示 {vs.length - errs.length} 条"
      for v in vs do IO.println (renderViolation v)
      return (if errs.isEmpty then 0 else 1)
  | "chronoanchors" :: td :: ad :: rest =>
    match ← loadChron td ad rest with
    | .error e =>
      IO.eprintln s!"标注解析失败：{e}"
      return 2
    | .ok (c, _) =>
      IO.println c.anchorList
      return 0
  | "chronocompare" :: td :: da :: db :: rest =>
    match ← loadChron td da rest, ← loadChron td db rest with
    | .ok (a, _), .ok (b, _) =>
      let ld := fun (c : ChronoFile.Chron) => do
        match optArg rest "--queries" with
        | some qp =>
          match Json.parse (← readUtf8 qp) >>= c.parseQueries with
          | .ok q => pure q
          | .error e => do IO.eprintln s!"查询解析失败：{e}"; pure []
        | none => pure []
      let qa ← ld a
      let qb ← ld b
      let keys := match optArg rest "--metrics" with
        | some k => k.splitOn ","
        | none => ["T", "A"]
      let ra := a.analyze qa keys
      let rb := b.analyze qb keys
      let rep := ChronoFile.renderCompare a b ra rb ((optArg rest "--nameA").getD "A") ((optArg rest "--nameB").getD "B")
      IO.println rep
      if let some o := optArg rest "--out" then IO.FS.writeFile o (rep ++ "\n")
      return 0
    | .error e, _ =>
      IO.eprintln s!"标注解析失败（第一组）：{e}"
      return 2
    | _, .error e =>
      IO.eprintln s!"标注解析失败（第二组）：{e}"
      return 2
  | "chronostmts" :: td :: ad :: rest =>
    match ← loadChron td ad rest with
    | .error e =>
      IO.eprintln s!"标注解析失败：{e}"
      return 2
    | .ok (c00, _) =>
      let c ← match optArg rest "--reading" with
        | some rp =>
          match Json.parse (← readUtf8 rp) >>= ChronoFile.parseReadings with
          | .ok rs => pure (c00.applyReadings rs).1
          | .error e =>
            IO.eprintln s!"读法解析失败：{e}"
            return 2
        | none => pure c00
      match c.stmtScan ((optArg rest "--metric").getD "T") with
      | none =>
        IO.eprintln "无此度量或求解失败"
        return 1
      | some (k, rows) =>
        let rep := ChronoFile.renderStmtScan c k rows
        match optArg rest "--out" with
        | some o => IO.FS.writeFile o rep
        | none => IO.println rep
        return 0
  | "chronolayer" :: td :: ad :: spec :: rest =>
    match ← loadChron td ad rest with
    | .error e =>
      IO.eprintln s!"标注解析失败：{e}"
      return 2
    | .ok (c00, _) =>
      let c ← match optArg rest "--reading" with
        | some rp =>
          match Json.parse (← readUtf8 rp) >>= ChronoFile.parseReadings with
          | .ok rs => pure (c00.applyReadings rs).1
          | .error e =>
            IO.eprintln s!"读法解析失败：{e}"
            return 2
        | none => pure c00
      IO.println (c.layerReport ((optArg rest "--metric").getD "T") (ChronoFile.parseChSet spec))
      return 0
  | "chronolayers" :: td :: ad :: rest =>
    match ← loadChron td ad rest with
    | .error e =>
      IO.eprintln s!"标注解析失败：{e}"
      return 2
    | .ok (c00, _) =>
      let c ← match optArg rest "--reading" with
        | some rp =>
          match Json.parse (← readUtf8 rp) >>= ChronoFile.parseReadings with
          | .ok rs => pure (c00.applyReadings rs).1
          | .error e =>
            IO.eprintln s!"读法解析失败：{e}"
            return 2
        | none => pure c00
      let key := (optArg rest "--metric").getD "T"
      let num := fun (nm : String) (d : Nat) => ((optArg rest nm).bind String.toNat?).getD d
      let chs := c.chapters.mergeSort (· ≤ ·)
      let sets := match optArg rest "--random" with
        | some _ => ChronoFile.randomSets chs (num "--size" 5) (num "--random" 1000) (num "--seed" 20261226)
        | none => ChronoFile.blockUnions (chs.headD 1) (chs.getLastD 1) (num "--maxlen" 6) (num "--maxtot" 6)
      IO.eprintln s!"{sets.length} 个候选稿层"
      let rep := ChronoFile.renderSetScan (c.setScan key sets)
      if let some o := optArg rest "--out" then IO.FS.writeFile o (rep ++ "\n") else IO.println rep
      return 0
  | "chronoscan" :: td :: ad :: rest =>
    match ← loadChron td ad rest with
    | .error e =>
      IO.eprintln s!"标注解析失败：{e}"
      return 2
    | .ok (c00, _) =>
      let c0 ← match optArg rest "--reading" with
        | some rp =>
          match Json.parse (← readUtf8 rp) >>= ChronoFile.parseReadings with
          | .ok rs => pure (c00.applyReadings rs).1
          | .error e =>
            IO.eprintln s!"读法解析失败：{e}"
            return 2
        | none => pure c00
      let c := match optArg rest "--tol" with
        | some t =>
          match t.splitOn "," with
          | [d, u] => c0.widen (d.toNat?.getD 0) (u.toNat?.getD 0)
          | _ => c0
        | none => c0
      let key := (optArg rest "--metric").getD "T"
      let maxLen := ((optArg rest "--maxlen").bind String.toNat?).getD 1
      let t0 ← IO.monoMsNow
      let rows := c.blockScan key maxLen (!rest.contains "--noshare")
      let rep := ChronoFile.renderScan rows (c.kMetric key)
      let t1 ← IO.monoMsNow
      IO.eprintln s!"扫描 {rows.length} 个块，用时 {(t1 - t0) / 1000} 秒"
      if let some o := optArg rest "--out" then IO.FS.writeFile o (rep ++ "\n") else IO.println rep
      return 0
  | "chrono" :: td :: ad :: rest =>
    match ← loadChron td ad rest with
    | .error e =>
      IO.eprintln s!"标注解析失败：{e}"
      return 2
    | .ok (c00, texts) =>
      let c0 ← match optArg rest "--reading" with
        | some rp =>
          match Json.parse (← readUtf8 rp) >>= ChronoFile.parseReadings with
          | .ok rs =>
            let (c', cnt) := c00.applyReadings rs
            for (r, k) in rs.zip cnt do
              IO.eprintln s!"读法「{r.quote}」{r.note}：命中 {k} 条{if r.drop then "（删去）" else ""}"
            pure c'
          | .error e =>
            IO.eprintln s!"读法解析失败：{e}"
            return 2
        | none => pure c00
      let c1 := match optArg rest "--tol" with
        | some t =>
          match t.splitOn "," with
          | [d, u] => c0.widen (d.toNat?.getD 0) (u.toNat?.getD 0)
          | _ => c0
        | none => c0
      -- 稿层：--only 只保留这些回的陈述，--except 去掉这些回的陈述；主线时间线一律保留
      let c2 := match optArg rest "--only" with
        | some sp => let L := ChronoFile.parseChSet sp; c1.restrict (fun s => c1.isTimeline s || L.contains s.ch)
        | none => c1
      let c := match optArg rest "--except" with
        | some sp => let L := ChronoFile.parseChSet sp; c2.restrict (fun s => c2.isTimeline s || !L.contains s.ch)
        | none => c2
      let qs ← match optArg rest "--queries" with
        | some qp =>
          match Json.parse (← readUtf8 qp) >>= c.parseQueries with
          | .ok q => pure q
          | .error e =>
            IO.eprintln s!"查询解析失败：{e}"
            return 2
        | none => pure []
      let title := (optArg rest "--title").getD "年代学"
      let vs := ChronoFile.lintChron c texts
      let keys := match optArg rest "--metrics" with
        | some k => k.splitOn ","
        | none => ["T", "A"]
      let a := c.analyze qs keys
      let report := ChronoFile.renderChron c a vs title
      IO.println report
      if let some o := optArg rest "--out" then IO.FS.writeFile o (report ++ "\n")
      if let some o := optArg rest "--cert" then
        let ns := ChronoFile.sanitize ((System.FilePath.mk o).fileStem.getD "ChronoCert")
        IO.FS.writeFile o (ChronoFile.renderChronCert c a ns title)
        IO.println s!"已写出证书 {o}"
      return (if vs.any isErr then 1 else 0)
  | ["paras", tp] =>
    let ps := paragraphs (← readUtf8 tp)
    for i in [0:ps.size] do
      IO.println s!"[{i + 1}] {ps[i]!}"
    return 0
  | "check" :: tp :: mp :: rest =>
    match ← loadCtx tp mp with
    | .error e =>
      IO.eprintln s!"模型解析失败：{e}"
      return 2
    | .ok c =>
      let results := allRules.map fun r => (r, r.check c)
      let findings := allAnalyzers.map fun a => (a, a.run c)
      let report := renderReport c results findings
      IO.println report
      if let some o := optArg rest "--out" then IO.FS.writeFile o (report ++ "\n")
      if let some o := optArg rest "--json" then IO.FS.writeFile o ((reportJson c results findings).pretty ++ "\n")
      let hasErr := results.any fun (_, vs) => vs.any isErr
      return (if hasErr then 1 else 0)
  | ["lint", tp, mp] =>
    -- 只做 K0/K1（证据与声音）：标注流水线里给标注者的反馈只能到这一层，
    -- 否则标注者可能为了消掉矛盾而改标注，把真正的缺陷藏起来
    match ← loadCtx tp mp with
    | .error e =>
      IO.eprintln s!"模型解析失败：{e}"
      return 2
    | .ok c =>
      let results := (allRules.filter fun r => r.id == "K0" || r.id == "K1").map fun r => (r, r.check c)
      for (r, vs) in results do
        IO.println s!"{r.id} {r.title}：{(vs.filter isErr).length} 错误 / {(vs.filter (!isErr ·)).length} 警告"
        for v in vs do IO.println (renderViolation v)
      let hints := timeIslands c.model
      IO.println s!"L 完整性提示：{hints.length} 条"
      for v in hints do IO.println (renderViolation v)
      return (if results.any (fun (_, vs) => vs.any isErr) then 1 else 0)
  | "cert" :: tp :: mp :: rest =>
    match ← loadCtx tp mp, optArg rest "--out" with
    | .error e, _ =>
      IO.eprintln s!"模型解析失败：{e}"
      return 2
    | .ok _, none =>
      IO.eprintln usage
      return 2
    | .ok c, some o =>
      IO.FS.writeFile o (renderCert c.model c.paras (!rest.contains "--fast"))
      IO.println s!"已写出 {o}"
      return 0
  | ["caselint", tp, cp] =>
    -- 只查格式与引文：给标注者的唯一反馈（不给分析结果，免得为了结论去改标注）
    let ps := paragraphs (← readUtf8 tp)
    match Json.parse (← readUtf8 cp) >>= CaseFile.parseCase with
    | .error e =>
      IO.eprintln s!"案卷解析失败：{e}"
      return 2
    | .ok cm =>
      let cites := CaseFile.checkCaseCites cm ps
      IO.println s!"格式：通过（{cm.atoms.size} 个命题、{cm.voices.size} 个声音、{cm.background.size} 条背景、{cm.stmts.size} 条陈述、{cm.hyps.length} 个假说）"
      IO.println s!"引文：{cites.length} 处问题"
      for v in cites do IO.println (renderViolation v)
      let noCite := cm.stmts.toList.filter fun s => s.cite.isNone && s.kind != "default"
      if !noCite.isEmpty then
        IO.println s!"提示：{noCite.length} 条非推定陈述没有引文：{", ".intercalate (noCite.map (·.id))}"
      return (if cites.isEmpty then 0 else 1)
  | "case" :: tp :: cp :: rest =>
    let ps := paragraphs (← readUtf8 tp)
    match Json.parse (← readUtf8 cp) >>= CaseFile.parseCase with
    | .error e =>
      IO.eprintln s!"案卷解析失败：{e}"
      return 2
    | .ok cm =>
      let cites := CaseFile.checkCaseCites cm ps
      let a := cm.analyze
      let report := CaseFile.renderCase cm a cites
      IO.println report
      if let some o := optArg rest "--out" then IO.FS.writeFile o (report ++ "\n")
      if let some o := optArg rest "--cert" then
        let ns := CaseFile.sanitize ((System.FilePath.mk o).fileStem.getD "CaseCert")
        IO.FS.writeFile o (CaseFile.renderCaseCert cm a ns)
        IO.println s!"已写出证书 {o}"
      return (if cites.isEmpty then 0 else 1)
  | _ =>
    IO.eprintln usage
    return 2
