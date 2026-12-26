/-
  来源分层：文本里的陈述不都是“故事世界中的事实”。
    叙述者之声                → 情节漏洞层（plotLayer）
    叙述者 + 可信的嵌入叙述者 → 基础层（baseLayer），如母亲讲述的往事
    基础层 + 某个人物的说法   → 人物层（charLayer），检验“他说的话与故事是否相容”
  两条元定理：
    · 不干涉：人物的任何说法，既不能制造、也不能消除情节漏洞；
    · 归责：叙述者层一致而基础层矛盾时，矛盾证书中必含来自嵌入叙述的陈述——
      也就是说，报告指认的“责任方”是被证明的，不是猜的。
-/
import LitCheck.Theory.Diff

namespace LitCheck.Theory

inductive Voice where
  | narrator
  | trusted (c : Nat)
  | char (c : Nat)
  deriving DecidableEq, Repr, Inhabited

def Voice.isNarr : Voice → Bool
  | .narrator => true
  | _ => false

def Voice.isBase : Voice → Bool
  | .narrator => true
  | .trusted _ => true
  | .char _ => false

structure SClaim where
  claim : TClaim
  voice : Voice
  deriving DecidableEq, Repr, Inhabited

def plotLayer (cs : List SClaim) : List TClaim := (cs.filter (·.voice.isNarr)).map (·.claim)
def baseLayer (cs : List SClaim) : List TClaim := (cs.filter (·.voice.isBase)).map (·.claim)
def charLayer (cs : List SClaim) (c : Nat) : List TClaim :=
  (cs.filter (fun s => s.voice.isBase || s.voice == .char c)).map (·.claim)

/-- 情节漏洞：叙述者之声自身的时间陈述不可同时成立。 -/
def PlotHole (cs : List SClaim) : Prop := ¬ Consistent (plotLayer cs)

/-- 不干涉定理：添加任意多条非叙述者的陈述，情节漏洞的判定不变。 -/
theorem plotHole_noninterference (cs extra : List SClaim)
    (h : ∀ s ∈ extra, s.voice.isNarr = false) : PlotHole (cs ++ extra) ↔ PlotHole cs := by
  unfold PlotHole plotLayer
  rw [List.filter_append]
  have : extra.filter (·.voice.isNarr) = [] :=
    List.filter_eq_nil_iff.mpr (fun s hs => by simp [h s hs])
  rw [this, List.append_nil]

/-- 一般归责：A 一致，而 k 证明 B 矛盾，则 k 中必有不属于 A 的约束。 -/
theorem blame_general (A B : List TClaim) (k : NegCycle) (hk : k.valid (encodeAll B) = true)
    (hA : Consistent A) : ∃ d ∈ k.edges, d ∉ encodeAll A := by
  by_cases hall : ∀ d ∈ k.edges, d ∈ encodeAll A
  · exfalso
    simp only [NegCycle.valid, Bool.and_eq_true, decide_eq_true_eq] at hk
    obtain ⟨⟨hw, hneg⟩, _⟩ := hk
    have hu := negCycle_unsat _ k.start k.edges (walkB_sound _ _ _ hw) hneg hall
    obtain ⟨x, hx⟩ := hA
    exact hu ⟨x, (encodeAll_correct x _).mpr hx⟩
  · exact Classical.byContradiction fun hne =>
      hall (fun d hd => Classical.byContradiction fun hnd => hne ⟨d, hd, hnd⟩)

/-- 归责定理：叙述者层一致、基础层被证书 k 证明矛盾时，
    k 中至少有一条约束出自某条“可信嵌入叙述”的陈述（而非叙述者）。 -/
theorem blame_source (cs : List SClaim) (k : NegCycle)
    (hk : k.valid (encodeAll (baseLayer cs)) = true) (hn : Consistent (plotLayer cs)) :
    ∃ d ∈ k.edges, ∃ s ∈ cs, s.voice.isBase = true ∧ s.voice.isNarr = false ∧ d ∈ s.claim.encode := by
  obtain ⟨d, hd, hnot⟩ := blame_general _ _ k hk hn
  refine ⟨d, hd, ?_⟩
  have hsub : d ∈ encodeAll (baseLayer cs) := by
    simp only [NegCycle.valid, Bool.and_eq_true, List.all_eq_true] at hk
    simpa using hk.2 d hd
  simp only [encodeAll, baseLayer, List.mem_flatMap, List.mem_map, List.mem_filter] at hsub
  obtain ⟨c, ⟨s, ⟨hs, hb⟩, rfl⟩, hdc⟩ := hsub
  refine ⟨s, hs, hb, ?_, hdc⟩
  cases hnarr : s.voice.isNarr
  · rfl
  · exfalso
    apply hnot
    simp only [encodeAll, plotLayer, List.mem_flatMap, List.mem_map, List.mem_filter]
    exact ⟨s.claim, ⟨s, ⟨hs, hnarr⟩, rfl⟩, hdc⟩

end LitCheck.Theory
