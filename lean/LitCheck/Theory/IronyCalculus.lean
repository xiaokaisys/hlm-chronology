/-
  戏剧反讽的四源定理（Four-Source Theorem of Dramatic Irony）

  这是一条关于叙事本身的定理，而不只是“程序符合定义”。

  模型
    叙述 = 按阅读顺序排列的场景单元。每个单元有
      · 场景时间 τ（故事时间）
      · 在场者 W（能感知这一单元所呈现内容的人物）
      · 符号 S（这一单元向读者、也向在场者呈现的可感知内容）
    读者在第 k 单元的证据 = 读者的文本外知识（所本的神话、史传、文类常识）+ 前 k+1 个单元的符号
    人物 c 在故事时间 t 的证据 = 天然知道的 + 场外得知（时刻 ≤ t）+ 亲历的、场景时间 ≤ t 的单元的符号
    知识 = 推断能力作用于证据。推断能力只假设单调：证据越多，推出的不会越少。
    读者与各人物的推断能力可以不同（读者会推理，人物可能看见了却读不懂）。

  对 c 的戏剧反讽（第 k 单元，命题 p）：c 在场，读者由其证据推知 p，c 由其证据推不出 p。

  定理 `four_sources`：任何一处戏剧反讽都至少有下列一个来源，并给出见证：
    ① 互文（intertextual）：读者的文本外知识中有 c 不具备的东西；
    ② 感知（perceptual）：读者读到的某个单元，c 不在场；
    ③ 时序（temporal）：读者读到的某个单元，场景时间晚于当下（预叙、或倒叙之后再回到过去）；
    ④ 解释（interpretive）：即使把读者的全部证据交给 c，c 也推不出 p。
  推论 `focalizer_immunity`：若聚焦者 f 在场于每个呈现符号的单元（聚焦忠实）、叙述顺时、
    f 具备读者的文本外知识、f 的推断能力不弱于读者，则 f 永远不会成为戏剧反讽的对象。
  独立性 `*_necessary`：四个条件中任去一个，推论即不成立（各有一个只违反该条件的反例，由内核检查）。

  文学含义
    要让读者“比人物知道得多”，作者必须付出四种代价之一：
      越出人物的感知（零聚焦、外部信道），打乱时序，让人物“看见了却读不懂”（天真的聚焦者），
      或者依靠读者早已知道的故事（重述、新编、历史小说）。
    第四种正是《故事新编》这类重写之作的结构性特征。
-/
namespace LitCheck.Theory.Calculus

structure NUnit where
  tau : Nat
  witnesses : List Nat
  signs : List Nat
  deriving Repr, DecidableEq, Inhabited

/-- 推断能力：由证据（一组符号）判断能否推出某命题。 -/
structure Capacity where
  infer : List Nat → Nat → Bool

/-- 单调：证据越多，推出的不会越少。四源定理只需要这一条。 -/
def Capacity.Mono (C : Capacity) : Prop :=
  ∀ e e' p, (∀ x ∈ e, x ∈ e') → C.infer e p = true → C.infer e' p = true

/-- C 的推断能力不弱于 D：由同样的证据，凡 D 推得出的 C 也推得出。 -/
def Capacity.Covers (C D : Capacity) : Prop :=
  ∀ e p, D.infer e p = true → C.infer e p = true

/-- 单步 Horn 推断：直接看到 p，或某条规则的前提全部看到而结论为 p。 -/
def horn (rules : List (List Nat × Nat)) : Capacity :=
  ⟨fun e p => e.contains p || rules.any (fun r => r.2 == p && r.1.all (fun q => e.contains q))⟩

theorem horn_mono (rules : List (List Nat × Nat)) : (horn rules).Mono := by
  intro e e' p hsub h
  simp only [horn, Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq, List.all_eq_true] at h ⊢
  rcases h with h | ⟨r, hr, hp, hall⟩
  · exact Or.inl (hsub _ h)
  · exact Or.inr ⟨r, hr, hp, fun q hq => hsub _ (hall q hq)⟩

theorem horn_covers_self (rules : List (List Nat × Nat)) : (horn rules).Covers (horn rules) :=
  fun _ _ h => h

structure Narr where
  units : List NUnit
  /-- 读者的文本外知识（符号）。 -/
  prior : List Nat := []
  /-- (人物, 符号)：人物天然知道。 -/
  innate : List (Nat × Nat) := []
  /-- (人物, 符号, 时刻)：人物在场外得知（被告知、推断、阅读……）。 -/
  offstage : List (Nat × Nat × Nat) := []
  deriving Repr, Inhabited

def readerEv (N : Narr) (k : Nat) : List Nat :=
  N.prior ++ (N.units.take (k + 1)).flatMap (·.signs)

def charEv (N : Narr) (c t : Nat) : List Nat :=
  (N.innate.filter (fun i => i.1 == c)).map (·.2) ++
  (N.offstage.filter (fun o => o.1 == c && decide (o.2.2 ≤ t))).map (·.2.1) ++
  (N.units.filter (fun u => u.witnesses.contains c && decide (u.tau ≤ t))).flatMap (·.signs)

/-- 第 k 单元处，对人物 c、关于 p 的戏剧反讽。 -/
def Irony (N : Narr) (R : Capacity) (C : Nat → Capacity) (c p k : Nat) : Prop :=
  match N.units[k]? with
  | some u => c ∈ u.witnesses ∧ R.infer (readerEv N k) p = true ∧ (C c).infer (charEv N c u.tau) p = false
  | none => False

instance (N : Narr) (R : Capacity) (C : Nat → Capacity) (c p k : Nat) : Decidable (Irony N R C c p k) := by
  unfold Irony; split <;> infer_instance

/-! ## 四个来源 -/

def Intertextual (N : Narr) (c t : Nat) : Prop :=
  ∃ x ∈ N.prior, x ∉ charEv N c t

def Perceptual (N : Narr) (k c t : Nat) : Prop :=
  ∃ u ∈ N.units.take (k + 1), ∃ x ∈ u.signs, x ∉ charEv N c t ∧ c ∉ u.witnesses

def Temporal (N : Narr) (k c t : Nat) : Prop :=
  ∃ u ∈ N.units.take (k + 1), ∃ x ∈ u.signs, x ∉ charEv N c t ∧ t < u.tau

def Interpretive (N : Narr) (C : Nat → Capacity) (k c p : Nat) : Prop :=
  (C c).infer (readerEv N k) p = false

instance (N : Narr) (c t : Nat) : Decidable (Intertextual N c t) := by unfold Intertextual; infer_instance
instance (N : Narr) (k c t : Nat) : Decidable (Perceptual N k c t) := by unfold Perceptual; infer_instance
instance (N : Narr) (k c t : Nat) : Decidable (Temporal N k c t) := by unfold Temporal; infer_instance
instance (N : Narr) (C : Nat → Capacity) (k c p : Nat) : Decidable (Interpretive N C k c p) := by
  unfold Interpretive; infer_instance

theorem mem_charEv_unit (N : Narr) (c t : Nat) (u : NUnit) (x : Nat)
    (hu : u ∈ N.units) (hw : c ∈ u.witnesses) (ht : u.tau ≤ t) (hx : x ∈ u.signs) :
    x ∈ charEv N c t := by
  unfold charEv
  simp only [List.mem_append, List.mem_flatMap, List.mem_filter, Bool.and_eq_true,
    List.contains_iff_mem, decide_eq_true_eq]
  exact Or.inr ⟨u, ⟨hu, hw, ht⟩, hx⟩

theorem mem_charEv_innate (N : Narr) (c t x : Nat) (h : (c, x) ∈ N.innate) : x ∈ charEv N c t := by
  unfold charEv
  simp only [List.mem_append, List.mem_map, List.mem_filter, beq_iff_eq]
  exact Or.inl (Or.inl ⟨(c, x), ⟨h, rfl⟩, rfl⟩)

/-- 四源定理。只假设 c 的推断能力单调。 -/
theorem four_sources (N : Narr) (R : Capacity) (C : Nat → Capacity) (c p k : Nat)
    (hmono : (C c).Mono) (h : Irony N R C c p k) :
    ∃ u, N.units[k]? = some u ∧
      (Intertextual N c u.tau ∨ Perceptual N k c u.tau ∨ Temporal N k c u.tau ∨ Interpretive N C k c p) := by
  unfold Irony at h
  split at h
  · rename_i u hk
    obtain ⟨_, _, hC⟩ := h
    refine ⟨u, hk, ?_⟩
    by_cases h4 : Interpretive N C k c p
    · exact Or.inr (Or.inr (Or.inr h4))
    by_cases h1 : Intertextual N c u.tau
    · exact Or.inl h1
    by_cases h2 : Perceptual N k c u.tau
    · exact Or.inr (Or.inl h2)
    by_cases h3 : Temporal N k c u.tau
    · exact Or.inr (Or.inr (Or.inl h3))
    exfalso
    have hsub : ∀ x ∈ readerEv N k, x ∈ charEv N c u.tau := by
      intro x hx
      apply Classical.byContradiction
      intro hn
      simp only [readerEv, List.mem_append, List.mem_flatMap] at hx
      rcases hx with hx | ⟨u', hu', hxs⟩
      · exact h1 ⟨x, hx, hn⟩
      · by_cases hw' : c ∈ u'.witnesses
        · apply h3 ⟨u', hu', x, hxs, hn, ?_⟩
          apply Classical.byContradiction
          intro hlt
          exact hn (mem_charEv_unit N c u.tau u' x (List.mem_of_mem_take hu') hw' (by omega) hxs)
        · exact h2 ⟨u', hu', x, hxs, hn, hw'⟩
    have hR : (C c).infer (readerEv N k) p = true := by
      unfold Interpretive at h4; simpa using h4
    have := hmono _ _ _ hsub hR
    rw [this] at hC
    exact Bool.noConfusion hC
  · exact h.elim

/-! ## 相对化：来源落在“读者据以推知 p 的那部分证据”之内

  `four_sources` 只说证据有缺口，缺口未必与 p 有关。下面把它相对化到任一足以让读者推出 p 的
  证据子集 e0：来源的见证必取自 e0。取 e0 为读者推出 p 的最小依据，来源就是“关于 p 的”来源。 -/

def IntertextualOn (N : Narr) (e0 : List Nat) (c t : Nat) : Prop :=
  ∃ x ∈ e0, x ∈ N.prior ∧ x ∉ charEv N c t

def PerceptualOn (N : Narr) (e0 : List Nat) (k c t : Nat) : Prop :=
  ∃ u ∈ N.units.take (k + 1), ∃ x ∈ e0, x ∈ u.signs ∧ x ∉ charEv N c t ∧ c ∉ u.witnesses

def TemporalOn (N : Narr) (e0 : List Nat) (k c t : Nat) : Prop :=
  ∃ u ∈ N.units.take (k + 1), ∃ x ∈ e0, x ∈ u.signs ∧ x ∉ charEv N c t ∧ t < u.tau

def InterpretiveOn (C : Nat → Capacity) (e0 : List Nat) (c p : Nat) : Prop :=
  (C c).infer e0 p = false

instance (N : Narr) (e0 : List Nat) (c t : Nat) : Decidable (IntertextualOn N e0 c t) := by
  unfold IntertextualOn; infer_instance
instance (N : Narr) (e0 : List Nat) (k c t : Nat) : Decidable (PerceptualOn N e0 k c t) := by
  unfold PerceptualOn; infer_instance
instance (N : Narr) (e0 : List Nat) (k c t : Nat) : Decidable (TemporalOn N e0 k c t) := by
  unfold TemporalOn; infer_instance
instance (C : Nat → Capacity) (e0 : List Nat) (c p : Nat) : Decidable (InterpretiveOn C e0 c p) := by
  unfold InterpretiveOn; infer_instance

/-- 相对化的四源定理：对任一足以让读者推出 p 的证据子集 e0，反讽至少有一个来源，且见证取自 e0。 -/
theorem four_sources_on (N : Narr) (R : Capacity) (C : Nat → Capacity) (c p k : Nat)
    (hmono : (C c).Mono) (h : Irony N R C c p k)
    (e0 : List Nat) (he0 : ∀ x ∈ e0, x ∈ readerEv N k) :
    ∃ u, N.units[k]? = some u ∧
      (IntertextualOn N e0 c u.tau ∨ PerceptualOn N e0 k c u.tau ∨ TemporalOn N e0 k c u.tau ∨
       InterpretiveOn C e0 c p) := by
  unfold Irony at h
  split at h
  · rename_i u hk
    obtain ⟨_, _, hC⟩ := h
    refine ⟨u, hk, ?_⟩
    by_cases h4 : InterpretiveOn C e0 c p
    · exact Or.inr (Or.inr (Or.inr h4))
    by_cases h1 : IntertextualOn N e0 c u.tau
    · exact Or.inl h1
    by_cases h2 : PerceptualOn N e0 k c u.tau
    · exact Or.inr (Or.inl h2)
    by_cases h3 : TemporalOn N e0 k c u.tau
    · exact Or.inr (Or.inr (Or.inl h3))
    exfalso
    have hsub : ∀ x ∈ e0, x ∈ charEv N c u.tau := by
      intro x hx0
      apply Classical.byContradiction
      intro hn
      have hx := he0 x hx0
      simp only [readerEv, List.mem_append, List.mem_flatMap] at hx
      rcases hx with hx | ⟨u', hu', hxs⟩
      · exact h1 ⟨x, hx0, hx, hn⟩
      · by_cases hw' : c ∈ u'.witnesses
        · apply h3 ⟨u', hu', x, hx0, hxs, hn, ?_⟩
          apply Classical.byContradiction
          intro hlt
          exact hn (mem_charEv_unit N c u.tau u' x (List.mem_of_mem_take hu') hw' (by omega) hxs)
        · exact h2 ⟨u', hu', x, hx0, hxs, hn, hw'⟩
    have hR : (C c).infer e0 p = true := by
      unfold InterpretiveOn at h4; simpa using h4
    have := hmono _ _ _ hsub hR
    rw [this] at hC
    exact Bool.noConfusion hC
  · exact h.elim

/-! ## 聚焦者豁免定理 -/

/-- 聚焦忠实：凡呈现符号的单元，聚焦者 f 都在场。 -/
def Faithful (N : Narr) (f : Nat) : Prop := ∀ u ∈ N.units, u.signs ≠ [] → f ∈ u.witnesses

/-- 顺时：场景时间随阅读顺序不减。 -/
def Chrono (N : Narr) : Prop := N.units.Pairwise (fun a b => a.tau ≤ b.tau)

/-- 共享背景：读者的文本外知识，f 都天然知道。 -/
def SharedPrior (N : Narr) (f : Nat) : Prop := ∀ x ∈ N.prior, (f, x) ∈ N.innate

instance (N : Narr) (f : Nat) : Decidable (Faithful N f) := by unfold Faithful; infer_instance
instance (N : Narr) : Decidable (Chrono N) := by unfold Chrono; infer_instance
instance (N : Narr) (f : Nat) : Decidable (SharedPrior N f) := by unfold SharedPrior; infer_instance

theorem prefix_tau_le (N : Narr) (hC : Chrono N) (k : Nat) (u u' : NUnit)
    (hk : N.units[k]? = some u) (hu' : u' ∈ N.units.take (k + 1)) : u'.tau ≤ u.tau := by
  have ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hk
  have hsplit : N.units = N.units.take k ++ N.units.drop k := (List.take_append_drop k N.units).symm
  have hdrop : N.units.drop k = N.units[k] :: N.units.drop (k + 1) := List.drop_eq_getElem_cons hlt
  rw [List.take_add_one, List.mem_append] at hu'
  rcases hu' with h | h
  · have hp : (N.units.take k ++ N.units.drop k).Pairwise (fun a b => a.tau ≤ b.tau) := by
      rw [← hsplit]; exact hC
    exact (List.pairwise_append.mp hp).2.2 u' h u (by rw [hdrop, heq]; simp)
  · rw [hk] at h
    simp at h
    rw [h]; exact Nat.le_refl _

/-- 聚焦者豁免：聚焦忠实、顺时、共享背景、推断能力不弱于读者 ⇒ 聚焦者永不是戏剧反讽的对象。 -/
theorem focalizer_immunity (N : Narr) (R : Capacity) (C : Nat → Capacity) (f : Nat)
    (hmono : (C f).Mono) (hF : Faithful N f) (hC : Chrono N) (hB : SharedPrior N f)
    (hK : (C f).Covers R) : ∀ p k, ¬ Irony N R C f p k := by
  intro p k h
  have hR : R.infer (readerEv N k) p = true := by
    unfold Irony at h; split at h
    · exact h.2.1
    · exact h.elim
  obtain ⟨u, hk, hs⟩ := four_sources N R C f p k hmono h
  rcases hs with ⟨x, hx, hn⟩ | ⟨u', hu', x, hxs, _, hw⟩ | ⟨u', hu', x, hxs, _, hlt⟩ | h4
  · exact hn (mem_charEv_innate N f u.tau x (hB x hx))
  · exact hw (hF u' (List.mem_of_mem_take hu') (List.ne_nil_of_mem hxs))
  · have := prefix_tau_le N hC k u u' hk hu'; omega
  · unfold Interpretive at h4
    rw [hK _ _ hR] at h4
    exact Bool.noConfusion h4

/-- 公开叙述：人人在场、顺时、背景与能力相同，则没有任何戏剧反讽。 -/
theorem public_no_irony (N : Narr) (R : Capacity) (C : Nat → Capacity) (cast : List Nat)
    (hpub : ∀ u ∈ N.units, ∀ c ∈ cast, c ∈ u.witnesses) (hC : Chrono N)
    (hB : ∀ c ∈ cast, SharedPrior N c) (hmono : ∀ c, (C c).Mono) (hK : ∀ c, (C c).Covers R) :
    ∀ c ∈ cast, ∀ p k, ¬ Irony N R C c p k := fun c hc =>
  focalizer_immunity N R C c (hmono c) (fun u hu _ => hpub u hu c hc) hC (hB c hc) (hK c)

/-! ## 独立性：四个条件各有一个只违反它自己的反例（内核检查），故缺一不可

  每个反例都是“聚焦者 0 在第 1 单元成为关于命题 7 的反讽对象”，且四个来源中恰好只有一个成立。 -/

def plain : Capacity := horn []
def reasoner : Capacity := horn [([3], 7)]
def naive : Nat → Capacity := fun _ => plain

/-- ① 互文：读者早知 7（所本的故事），人物不知；其余一切对等。 -/
def exPrior : Narr := { units := [⟨0, [0], []⟩, ⟨1, [0], []⟩], prior := [7] }
/-- ② 感知：第 0 单元在聚焦者不在场时呈现 7（越权、零聚焦）。 -/
def exPercept : Narr := { units := [⟨0, [1], [7]⟩, ⟨1, [0], []⟩] }
/-- ③ 时序：先叙较晚的场景（τ=5，聚焦者在场，呈现 7），再回到较早的场景（τ=1）。 -/
def exTime : Narr := { units := [⟨5, [0], [7]⟩, ⟨1, [0], []⟩] }
/-- ④ 解释：聚焦者看见了符号 3，读者由 3 推出 7，聚焦者推不出（天真的聚焦者）。 -/
def exNaive : Narr := { units := [⟨0, [0], [3]⟩, ⟨1, [0], []⟩] }

theorem exPrior_facts :
    Irony exPrior plain naive 0 7 1 ∧
    Intertextual exPrior 0 1 ∧ ¬ Perceptual exPrior 1 0 1 ∧ ¬ Temporal exPrior 1 0 1 ∧ ¬ Interpretive exPrior naive 1 0 7 ∧
    Faithful exPrior 0 ∧ Chrono exPrior ∧ ¬ SharedPrior exPrior 0 := by decide

theorem exPercept_facts :
    Irony exPercept plain naive 0 7 1 ∧
    ¬ Intertextual exPercept 0 1 ∧ Perceptual exPercept 1 0 1 ∧ ¬ Temporal exPercept 1 0 1 ∧ ¬ Interpretive exPercept naive 1 0 7 ∧
    ¬ Faithful exPercept 0 ∧ Chrono exPercept ∧ SharedPrior exPercept 0 := by decide

theorem exTime_facts :
    Irony exTime plain naive 0 7 1 ∧
    ¬ Intertextual exTime 0 1 ∧ ¬ Perceptual exTime 1 0 1 ∧ Temporal exTime 1 0 1 ∧ ¬ Interpretive exTime naive 1 0 7 ∧
    Faithful exTime 0 ∧ ¬ Chrono exTime ∧ SharedPrior exTime 0 := by decide

theorem exNaive_facts :
    Irony exNaive reasoner naive 0 7 1 ∧
    ¬ Intertextual exNaive 0 1 ∧ ¬ Perceptual exNaive 1 0 1 ∧ ¬ Temporal exNaive 1 0 1 ∧ Interpretive exNaive naive 1 0 7 ∧
    Faithful exNaive 0 ∧ Chrono exNaive ∧ SharedPrior exNaive 0 := by decide

theorem naive_not_covers : ¬ (naive 0).Covers reasoner := by
  intro h
  have := h [3] 7 (by decide)
  exact absurd this (by decide)

/-- 去掉“共享背景”，豁免不成立。 -/
theorem prior_necessary :
    ¬ ∀ (N : Narr) (R : Capacity) (C : Nat → Capacity) (f : Nat),
      (C f).Mono → Faithful N f → Chrono N → (C f).Covers R → ∀ p k, ¬ Irony N R C f p k := by
  intro h
  exact h exPrior plain naive 0 (horn_mono []) exPrior_facts.2.2.2.2.2.1 exPrior_facts.2.2.2.2.2.2.1
    (horn_covers_self []) 7 1 exPrior_facts.1

/-- 去掉“聚焦忠实”，豁免不成立。 -/
theorem faithful_necessary :
    ¬ ∀ (N : Narr) (R : Capacity) (C : Nat → Capacity) (f : Nat),
      (C f).Mono → Chrono N → SharedPrior N f → (C f).Covers R → ∀ p k, ¬ Irony N R C f p k := by
  intro h
  exact h exPercept plain naive 0 (horn_mono []) exPercept_facts.2.2.2.2.2.2.1 exPercept_facts.2.2.2.2.2.2.2
    (horn_covers_self []) 7 1 exPercept_facts.1

/-- 去掉“顺时”，豁免不成立。 -/
theorem chrono_necessary :
    ¬ ∀ (N : Narr) (R : Capacity) (C : Nat → Capacity) (f : Nat),
      (C f).Mono → Faithful N f → SharedPrior N f → (C f).Covers R → ∀ p k, ¬ Irony N R C f p k := by
  intro h
  exact h exTime plain naive 0 (horn_mono []) exTime_facts.2.2.2.2.2.1 exTime_facts.2.2.2.2.2.2.2
    (horn_covers_self []) 7 1 exTime_facts.1

/-- 去掉“推断能力不弱于读者”，豁免不成立。 -/
theorem competence_necessary :
    ¬ ∀ (N : Narr) (R : Capacity) (C : Nat → Capacity) (f : Nat),
      (C f).Mono → Faithful N f → Chrono N → SharedPrior N f → ∀ p k, ¬ Irony N R C f p k := by
  intro h
  exact h exNaive reasoner naive 0 (horn_mono []) exNaive_facts.2.2.2.2.2.1 exNaive_facts.2.2.2.2.2.2.1
    exNaive_facts.2.2.2.2.2.2.2 7 1 exNaive_facts.1

/-! ## 附：倒叙中的“回溯性无知”

  顺时叙述中，人物的证据随阅读单调增长；一旦倒叙，读者会看到一个“比上一场更无知”的人物。 -/

theorem charEv_mono_time (N : Narr) (c t t' : Nat) (h : t ≤ t') :
    ∀ x ∈ charEv N c t, x ∈ charEv N c t' := by
  intro x hx
  unfold charEv at hx ⊢
  simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_flatMap, Bool.and_eq_true,
    beq_iff_eq, List.contains_iff_mem, decide_eq_true_eq] at hx ⊢
  rcases hx with (hx | ⟨o, ⟨ho, hc, ht⟩, rfl⟩) | ⟨u, ⟨hu, hw, ht⟩, hxs⟩
  · exact Or.inl (Or.inl hx)
  · exact Or.inl (Or.inr ⟨o, ⟨ho, hc, by omega⟩, rfl⟩)
  · exact Or.inr ⟨u, ⟨hu, hw, by omega⟩, hxs⟩

/-- 顺时叙述中，人物在后一单元的证据包含前一单元的证据。 -/
theorem knowledge_grows (N : Narr) (hC : Chrono N) (c i j : Nat) (u v : NUnit) (hij : i < j)
    (hu : N.units[i]? = some u) (hv : N.units[j]? = some v) :
    ∀ x ∈ charEv N c u.tau, x ∈ charEv N c v.tau := by
  apply charEv_mono_time
  have hu' : u ∈ N.units.take (j + 1) := by
    have ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hu
    rw [← heq]
    exact List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩
  exact prefix_tau_le N hC j v u hv hu'

/-- 回溯性无知的实例：倒叙使人物在后一单元比前一单元“知道得少”。 -/
theorem retrograde_ignorance :
    charEv exTime 0 5 = [7] ∧ charEv exTime 0 1 = [] := by decide

end LitCheck.Theory.Calculus
