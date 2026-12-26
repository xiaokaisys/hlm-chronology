# 《红楼梦》纪年的机器检验：标注、程序与证明文件

本仓库收录论文《〈红楼梦〉纪年的机器检验——以最少舍弃原则评议诸家年龄系年之说》所用的材料：

- 全部标注
- 标注规范
- 程序
- 证明文件

论文的做法如下：

1. 逐条摘出《红楼梦》原文明言的年龄、年龄差、相隔年数，以及由节令推出的先后，编成可计算的约束。
2. 以「舍弃原文最少」为准，求出最少舍弃数、必须舍弃的陈述，以及各家系年之说的代价。
3. 用定理证明器 Lean 4 核验这些结论。

## 仓库内容

| 位置 | 内容 |
|---|---|
| `lean/` | 检验程序 litcheck 的 Lean 4 源码。适用 Lean v4.37.1，不依赖外部数学库 |
| `docs/SPEC_CHRONO.md` | 年龄、年数一层的标注规范 |
| `docs/SPEC_DAY.md` | 月日一层的标注规范 |
| `docs/PREREG_*.md` | 统计检验的预注册说明：第六十四、六十七回检验，后四十回衔接检验 |
| `docs/RELIABILITY.md` | 两组标注的一致性 |
| `docs/CLAIMS_CORPUS.md` | 前人年龄、系年论断的汇编及出处 |
| `docs/FINDINGS_*.md` | 各项计算的记录 |

完整的工作目录放在 Release 附件里：

- **`hlm-chronology-data.zip`**，内含：
  - 源码；
  - 年龄、年数一层的两组标注 `annA/`、`annB/`；
  - 月日一层的标注 `annDA/`、`annDB/`、`annDM/`、`annDM2/` 等；
  - 查询文件、全部计算结果和脚本；
  - 抽检样本与复核记录，在 `review/` 下。
- **`hlm-chronology-certs.zip`**：Lean 证明文件。

## 如何重现

1. 安装 [elan](https://github.com/leanprover/elan)，再装 Lean 4 v4.37.1。解压 `hlm-chronology-data.zip`，在 `litcheck/` 目录下运行 `lake build`。
2. 单独核验一个证明文件：
   1. 把 `hlm-chronology-certs.zip` 解压到 `litcheck/examples/hlm/` 下；
   2. 在 `litcheck/` 目录下运行 `lake env lean examples/hlm/certs/<文件名>.lean`；
   3. 看文件末尾 `#print axioms` 的输出，应只依赖 `propext`、`Classical.choice`、`Quot.sound` 三条公理。
3. 计算脚本在 `litcheck/examples/hlm/` 下，用 Windows PowerShell 5.1 运行。例如 `certcheck.ps1` 生成并核验年龄、年数一层的证明文件。部分脚本写的是作者机器上的绝对路径，使用前请改成本地路径。

**查询结论的证明方式**：

- 对「某个量在一切最优方案中的取值范围」这类结论，证明文件证两件事：
  - 范围之外的值都被排除；
  - 每段连续可取值的两端确实可以取到。
- 段内其余各值可以取到，是程序求出的，没有逐值出证。
- 第十至十四回、第十八至二十三回月日一层的证明文件，自 2026-12-26 起按这种方式生成，核验时间从每个最长四十余分钟降到几秒。在这之前生成的其他证明文件仍逐值出证。

程序的命令行用法：不带参数运行 `litcheck`，即显示说明。年级计算的主命令是 `litcheck chrono <正文目录> <标注目录> [--queries q.json] [--reading r.json] [--cert c.lean] [--out o.txt]`。

## 标注的来历

**谁标的**：两组标注（甲组 `annA`、乙组 `annB`）都由大语言模型 Claude（Anthropic）按 `docs/SPEC_CHRONO.md` 完成。每组分成十份，每份八回，各份之间互不参看。月日一层第十至十四回、第十八至二十三回的标注，也借助同一模型完成。两组出自同一模型、同一规范，不是相互独立的证据。

**抽检**：从甲组以固定随机种子 20261226 抽取一百条，其中年龄、年数六十条，月日四十条，另请 DeepSeek 对照原文逐条复核。DeepSeek 判错四条、存疑一条。复查结果如下：

- 三条是交付复核的材料把只有下限的区间误写成了定值，标注本身无误；
- 一条是复核说明漏列了物候换算表，标注本身也无误；
- 确属误标的只有一条：月日一层 `c57_27`。

**改正**：改正后的标注在 `annDAfix/`，原标注没有改动。改正后，月日一层甲组的最少舍弃数由八条减为七条。复核材料与结果在 `review/` 下。

## 文本来源

- 以下目录里的《红楼梦》文本取自[维基文库](https://zh.wikisource.org/)，按 [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/) 再分发：
  - `raw/`、`zhi/`、`full/`；
  - `raw_cheng/`、`cheng/`；
  - `raw_jia/`、`jia/`。
- 引文对校用过一份第三方的庚辰本白文录文。它的再分发许可不明，没有收入本仓库。
