/-
  文本层：读入正文、切段、做逐字匹配。
  段落的切法必须和标注者看到的编号一致：`litcheck paras` 打印的就是这里的结果。
-/
namespace LitCheck

def isWs (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\r' || c == '\n' || c == '　' || c == '\uFEFF'

/-- 去掉首尾空白（含全角空格、BOM）。 -/
def trimWs (s : String) : String :=
  let l := s.toList.dropWhile isWs
  String.ofList (l.reverse.dropWhile isWs).reverse

/-- 标题行（# 开头）和注释行（<!-- 开头）不算正文。 -/
def isMetaLine (l : String) : Bool :=
  l.startsWith "#" || l.startsWith "<!--"

/-- 按空行切段，从 1 开始编号；同一段内的多行（如歌词）用换行连接。 -/
def paragraphs (s : String) : Array String := Id.run do
  let mut out : Array String := #[]
  let mut cur : List String := []
  for raw in s.splitOn "\n" do
    let l := trimWs raw
    if l.isEmpty || isMetaLine l then
      if !cur.isEmpty then
        out := out.push ("\n".intercalate cur.reverse)
        cur := []
    else
      cur := l :: cur
  if !cur.isEmpty then
    out := out.push ("\n".intercalate cur.reverse)
  return out

/-- 匹配时忽略换行，允许引文跨越歌词分行。 -/
def normChars (s : String) : List Char :=
  s.toList.filter (fun c => c != '\n' && c != '\r')

def isInfixL (pat : List Char) : List Char → Bool
  | [] => pat.isEmpty
  | s@(_ :: t) => pat.isPrefixOf s || isInfixL pat t

/-- `quote` 是否逐字出现在 `para` 中。 -/
def containsQuote (para quote : String) : Bool :=
  isInfixL (normChars quote) (normChars para)

/-- 引文在字符序列中的起始下标。 -/
def findIdxL (pat : List Char) (s : List Char) : Option Nat :=
  let rec go (s : List Char) (i : Nat) : Option Nat :=
    match s with
    | [] => if pat.isEmpty then some i else none
    | c :: t => if pat.isPrefixOf (c :: t) then some i else go t (i + 1)
  go s 0

def isOpenQ (c : Char) : Bool := c == '“' || c == '‘'
def isCloseQ (c : Char) : Bool := c == '”' || c == '’'

/-- 下标 i 处的引号深度：0 = 叙述者之声，1 = 引语内，2 = 引语中的引语。
    中文惯例：跨段引语每段以“开头、只在最后一段收，所以每段从 0 起算。 -/
def depthAt (cs : List Char) (i : Nat) : Nat :=
  (cs.take i).foldl (fun d c => if isOpenQ c then d + 1 else if isCloseQ c then d - 1 else d) 0

/-- 引文所处的引号深度（跳过引文自带的开引号）。找不到引文时为 none。 -/
def quoteDepth (para quote : String) : Option Nat :=
  let cs := normChars para
  let q := normChars quote
  (findIdxL q cs).map fun i => depthAt cs (i + (q.takeWhile isOpenQ).length)

def isSentEnd (c : Char) : Bool := c == '。' || c == '！' || c == '？' || c == '；'

/-- 包含引文的整句（以 。！？； 为界）。 -/
def sentenceAround (para quote : String) : Option String :=
  let cs := normChars para
  let q := normChars quote
  (findIdxL q cs).map fun i =>
    let before := (cs.take i).reverse.takeWhile (fun c => !isSentEnd c) |>.reverse
    let after := (cs.drop (i + q.length)).takeWhile (fun c => !isSentEnd c)
    String.ofList (before ++ q ++ after)

/-- 揣测标记：叙述者不直接断言人物内心、而以推测口吻给出。 -/
def hedgeMarkers : List String :=
  ["似乎", "仿佛", "好像", "好象", "像是", "大约", "大概", "也许", "许是", "想必", "恐怕", "依稀", "隐约"]

def isPunct (c : Char) : Bool :=
  c == '，' || c == '。' || c == '；' || c == '！' || c == '？' || c == '…' || c == '、' || c == '”' || c == '’'

/-- 句末的“似的”是揣测（“津津有味似的。”）；后接名词的“似的”是比喻（“乞丐似的男子”），不算。 -/
def hasFinalSide : List Char → Bool
  | '似' :: '的' :: rest => (match rest with
      | [] => true
      | c :: _ => isPunct c) || hasFinalSide ('的' :: rest)
  | _ :: rest => hasFinalSide rest
  | [] => false

/-- 引文所在句中出现的第一个揣测标记。 -/
def hedgeIn (para quote : String) : Option String :=
  match sentenceAround para quote with
  | some s =>
    match hedgeMarkers.find? (fun h => containsQuote s h) with
    | some h => some h
    | none => if hasFinalSide s.toList then some "似的" else none
  | none => none

/-- 在全文中找包含引文的第一段（1 起编号）。 -/
def findPara (paras : Array String) (quote : String) : Option Nat := Id.run do
  for i in [0:paras.size] do
    if containsQuote paras[i]! quote then
      return some (i + 1)
  return none

end LitCheck
