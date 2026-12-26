import LitCheck.Text
import LitCheck.Model
import LitCheck.Theory.Diff
import LitCheck.Theory.Layers
import LitCheck.Theory.Epistemic
import LitCheck.Theory.IronyCalculus
import LitCheck.Theory.Testimony
import LitCheck.Theory.Repair
import LitCheck.Kernel
import LitCheck.Case
import LitCheck.Theory.Chrono
import LitCheck.Chrono
import LitCheck.Narratology
import LitCheck.Scene
import LitCheck.Report
import LitCheck.Cert

namespace LitCheck

/-- 全部生效的规则：内核 + 叙事学 + 插件。插件在这里追加。 -/
def allRules : List Rule := kernelRules ++ narratologyRules

/-- 全部分析器（输出手法实例，不是违规）。 -/
def allAnalyzers : List Analyzer := narratologyAnalyzers ++ sceneAnalyzers

end LitCheck
