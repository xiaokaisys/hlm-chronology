/-
  证词逻辑：多个声音各执一词时，哪些组合能同时成立？什么在一切可能世界里都成立？至少要否定几份证词？

  模型
    · 命题变量 0, 1, 2, …；赋值 a : Nat → Bool 是一个“可能世界”。
    · 背景（物证、常识、作者明言的事实）：一组子句，视为公理。
    · 证词：某个声音断言的一组子句。
    · 声音集合 S 一致 ⟺ 存在一个世界同时满足背景与 S 中全部证词。

  证书（不必信任求解器）
    · 一致：给出见证世界，内核逐条核对。
    · 矛盾：给出一个“核”（若干子句）与它涉及的变量；内核穷举这些变量的全部取值，核对无一满足。
      `coreUnsat_sound` 保证这推出整体矛盾——只需穷举核里的变量，而非全部变量。
    · 必然：l 在 S 下必然成立 ⟺ S 加上 ¬l 矛盾（核证书）。可能：给出满足 l 的见证世界。

  完全刻画 `characterize`
    给出若干已证一致的组合 Ms 与若干已证矛盾的核 Cs，若每个声音子集要么含于某个 M、要么包含某个 C
    （纯组合条件，内核穷举核对），则：一个子集一致 ⟺ 它含于某个 M。
    于是 Ms 恰是全部极大一致组合；“至少要否定几份证词”= 总数 − 最大的 M 的大小（`min_rejections`）。
-/
namespace LitCheck.Theory.Testimony

structure Lit where
  v : Nat
  pos : Bool
  deriving Repr, DecidableEq, Inhabited

abbrev Clause := List Lit

def Lit.holds (a : Nat → Bool) (l : Lit) : Bool := a l.v == l.pos
def Lit.neg (l : Lit) : Lit := ⟨l.v, !l.pos⟩
def Clause.holds (a : Nat → Bool) (c : Clause) : Bool := c.any (Lit.holds a)
def SatAll (a : Nat → Bool) (cs : List Clause) : Bool := cs.all (Clause.holds a)

structure Testimony where
  voice : Nat
  clauses : List Clause
  deriving Repr, Inhabited

structure Case where
  background : List Clause
  testimonies : List Testimony
  deriving Repr, Inhabited

def Case.clausesOf (K : Case) (S : List Nat) : List Clause :=
  K.background ++ (K.testimonies.filter (fun t => S.contains t.voice)).flatMap (·.clauses)

def Consistent (K : Case) (S : List Nat) : Prop := ∃ a : Nat → Bool, SatAll a (K.clausesOf S) = true

def asgOfList (w : List Bool) : Nat → Bool := fun v => w.getD v false

theorem consistent_of_witness (K : Case) (S : List Nat) (w : List Bool)
    (h : SatAll (asgOfList w) (K.clausesOf S) = true) : Consistent K S := ⟨_, h⟩

theorem clausesOf_mono (K : Case) (S T : List Nat) (h : ∀ x ∈ S, x ∈ T) :
    ∀ c ∈ K.clausesOf S, c ∈ K.clausesOf T := by
  intro c hc
  simp only [Case.clausesOf, List.mem_append, List.mem_flatMap, List.mem_filter,
    List.contains_iff_mem] at hc ⊢
  rcases hc with hc | ⟨t, ⟨ht, hv⟩, hct⟩
  · exact Or.inl hc
  · exact Or.inr ⟨t, ⟨ht, h _ hv⟩, hct⟩

theorem satAll_sub (a : Nat → Bool) (A B : List Clause) (h : ∀ c ∈ A, c ∈ B)
    (hB : SatAll a B = true) : SatAll a A = true := by
  simp only [SatAll, List.all_eq_true] at hB ⊢
  exact fun c hc => hB c (h c hc)

/-- 反单调：相信的声音越少，越容易一致。 -/
theorem consistent_anti (K : Case) (S T : List Nat) (h : ∀ x ∈ S, x ∈ T) :
    Consistent K T → Consistent K S := fun ⟨a, ha⟩ => ⟨a, satAll_sub a _ _ (clausesOf_mono K S T h) ha⟩

/-! ## 核证书 -/

def asgOf (vs : List Nat) (b : List Bool) : Nat → Bool := fun v =>
  (((vs.zip b).find? (fun p => p.1 == v)).map (·.2)).getD false

def allAsg : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allAsg n).flatMap (fun b => [false :: b, true :: b])

def coreUnsat (vs : List Nat) (core : List Clause) : Bool :=
  core.all (fun c => c.all (fun l => vs.contains l.v)) &&
  (allAsg vs.length).all (fun b => !SatAll (asgOf vs b) core)

theorem mem_allAsg : ∀ b : List Bool, b ∈ allAsg b.length
  | [] => by simp [allAsg]
  | x :: bs => by
    simp only [List.length_cons, allAsg, List.mem_flatMap]
    exact ⟨bs, mem_allAsg bs, by cases x <;> simp⟩

theorem asgOf_map (a : Nat → Bool) : ∀ (vs : List Nat) (v : Nat), v ∈ vs → asgOf vs (vs.map a) v = a v
  | [], v, h => by simp at h
  | x :: xs, v, h => by
    unfold asgOf
    simp only [List.map_cons, List.zip_cons_cons, List.find?_cons]
    by_cases hx : x = v
    · subst hx; simp
    · have hxv : (x == v) = false := by simp [hx]
      rw [hxv]
      have hv : v ∈ xs := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hx
        · exact h
      exact asgOf_map a xs v hv

theorem clause_agree (a a' : Nat → Bool) (c : Clause) (h : ∀ l ∈ c, a l.v = a' l.v) :
    c.holds a = c.holds a' := by
  unfold Clause.holds
  induction c with
  | nil => rfl
  | cons l rest ih =>
    simp only [List.any_cons]
    rw [show l.holds a = l.holds a' by simp [Lit.holds, h l (List.mem_cons_self ..)]]
    rw [ih (fun l' hl' => h l' (List.mem_cons_of_mem _ hl'))]

theorem coreUnsat_sound (vs : List Nat) (core : List Clause) (h : coreUnsat vs core = true) :
    ∀ a, SatAll a core = false := by
  intro a
  simp only [coreUnsat, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
    Bool.not_eq_true'] at h
  obtain ⟨hvars, hall⟩ := h
  have hb := hall (vs.map a) (by
    have := mem_allAsg (vs.map a); rwa [List.length_map] at this)
  cases hs : SatAll a core
  · rfl
  · exfalso
    have : SatAll (asgOf vs (vs.map a)) core = true := by
      simp only [SatAll, List.all_eq_true] at hs ⊢
      intro c hc
      rw [clause_agree _ a c (fun l hl => asgOf_map a vs l.v (hvars c hc l hl))]
      exact hs c hc
    rw [this] at hb
    exact Bool.noConfusion hb

/-- 矛盾：核中的子句都出自 S 的子句，且核无一世界可满足，则 S 矛盾。 -/
theorem inconsistent_of_core (K : Case) (S : List Nat) (vs : List Nat) (core : List Clause)
    (hsub : core.all (fun c => (K.clausesOf S).contains c) = true) (h : coreUnsat vs core = true) :
    ¬ Consistent K S := by
  intro ⟨a, ha⟩
  have hs : ∀ c ∈ core, c ∈ K.clausesOf S := by
    simp only [List.all_eq_true, List.contains_iff_mem] at hsub; exact hsub
  have := satAll_sub a core _ hs ha
  rw [coreUnsat_sound vs core h a] at this
  exact Bool.noConfusion this

/-! ## 必然与可能 -/

/-- 在声音集合 S 之下 l 必然成立：一切与 S 一致的世界里 l 都真。 -/
def Necessary (K : Case) (S : List Nat) (l : Lit) : Prop :=
  ∀ a, SatAll a (K.clausesOf S) = true → l.holds a = true

/-- 在 S 之下 l 可能成立。 -/
def Possible (K : Case) (S : List Nat) (l : Lit) : Prop :=
  ∃ a, SatAll a (K.clausesOf S) = true ∧ l.holds a = true

theorem necessary_of_core (K : Case) (S : List Nat) (l : Lit) (vs : List Nat) (core : List Clause)
    (hsub : core.all (fun c => (K.clausesOf S ++ [[l.neg]]).contains c) = true)
    (h : coreUnsat vs core = true) : Necessary K S l := by
  intro a ha
  apply Classical.byContradiction
  intro hl
  have hneg : Clause.holds a [l.neg] = true := by
    simp only [Clause.holds, List.any_cons, List.any_nil, Bool.or_false, Lit.holds, Lit.neg]
    simp only [Lit.holds, Bool.not_eq_true, beq_eq_false_iff_ne, ne_eq] at hl
    cases h1 : a l.v <;> cases h2 : l.pos <;> simp_all
  have hall : SatAll a (K.clausesOf S ++ [[l.neg]]) = true := by
    simp only [SatAll, List.all_append, Bool.and_eq_true] at ha ⊢
    exact ⟨ha, by simp [hneg]⟩
  have hs : ∀ c ∈ core, c ∈ K.clausesOf S ++ [[l.neg]] := by
    simp only [List.all_eq_true, List.contains_iff_mem] at hsub; exact hsub
  have := satAll_sub a core _ hs hall
  rw [coreUnsat_sound vs core h a] at this
  exact Bool.noConfusion this

theorem possible_of_witness (K : Case) (S : List Nat) (l : Lit) (w : List Bool)
    (h : SatAll (asgOfList w) (K.clausesOf S) = true ∧ l.holds (asgOfList w) = true) :
    Possible K S l := ⟨_, h⟩

/-! ## 完全刻画与最少否定数 -/

def subsetsOf : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => (subsetsOf xs).flatMap (fun s => [s, x :: s])

def subB (A B : List Nat) : Bool := A.all (fun x => B.contains x)

theorem subB_iff (A B : List Nat) : subB A B = true ↔ ∀ x ∈ A, x ∈ B := by
  simp [subB, List.all_eq_true]

/-- 完全刻画：一个声音子集一致 ⟺ 它含于某个已证一致的组合。 -/
theorem characterize (K : Case) (voices : List Nat) (Ms Cs : List (List Nat))
    (hM : ∀ M ∈ Ms, Consistent K M) (hC : ∀ C ∈ Cs, ¬ Consistent K C)
    (hcover : (subsetsOf voices).all (fun S => Ms.any (fun M => subB S M) || Cs.any (fun C => subB C S)) = true) :
    ∀ S ∈ subsetsOf voices, (Consistent K S ↔ ∃ M ∈ Ms, ∀ x ∈ S, x ∈ M) := by
  intro S hS
  constructor
  · intro hcons
    simp only [List.all_eq_true, Bool.or_eq_true, List.any_eq_true] at hcover
    rcases hcover S hS with ⟨M, hM', hsub⟩ | ⟨C, hC', hsub⟩
    · exact ⟨M, hM', (subB_iff S M).mp hsub⟩
    · exact absurd (consistent_anti K C S ((subB_iff C S).mp hsub) hcons) (hC C hC')
  · intro ⟨M, hM', hsub⟩
    exact consistent_anti K S M hsub (hM M hM')

theorem subsetsOf_sublist : ∀ (voices S : List Nat), S ∈ subsetsOf voices → S.Sublist voices
  | [], S, h => by simp [subsetsOf] at h; subst h; exact List.Sublist.slnil
  | x :: xs, S, h => by
    simp only [subsetsOf, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
    obtain ⟨s, hs, hS⟩ := h
    rcases hS with rfl | rfl
    · exact (subsetsOf_sublist xs S hs).cons x
    · exact (subsetsOf_sublist xs s hs).cons_cons x

/-- 无重复的 S 含于 T，则 S 不比 T 长。 -/
theorem nodup_length_le : ∀ (S T : List Nat), S.Nodup → (∀ x ∈ S, x ∈ T) → S.length ≤ T.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, T, hnd, hsub => by
    have hx : x ∈ T := hsub x (List.mem_cons_self ..)
    have hnd' := List.nodup_cons.mp hnd
    have ih := nodup_length_le xs (T.erase x) hnd'.2 (fun y hy => by
      have hyx : y ≠ x := fun h => hnd'.1 (h ▸ hy)
      exact (List.mem_erase_of_ne hyx).mpr (hsub y (List.mem_cons_of_mem _ hy)))
    rw [List.length_erase_of_mem hx] at ih
    have : 0 < T.length := List.length_pos_of_mem hx
    simp only [List.length_cons]; omega

/-- 最少否定数：在完全刻画之下，任何一组可以同时相信的证词，规模都不超过最大的那个一致组合。 -/
theorem min_rejections (K : Case) (voices : List Nat) (hnd : voices.Nodup) (Ms Cs : List (List Nat))
    (hM : ∀ M ∈ Ms, Consistent K M) (hC : ∀ C ∈ Cs, ¬ Consistent K C)
    (hcover : (subsetsOf voices).all (fun S => Ms.any (fun M => subB S M) || Cs.any (fun C => subB C S)) = true)
    (bound : Nat) (hbound : ∀ M ∈ Ms, (M.filter (fun x => voices.contains x)).eraseDups.length ≤ bound) :
    ∀ S ∈ subsetsOf voices, Consistent K S → S.length ≤ bound := by
  intro S hS hcons
  obtain ⟨M, hM', hsub⟩ := (characterize K voices Ms Cs hM hC hcover S hS).mp hcons
  have hsl := subsetsOf_sublist voices S hS
  have hSnd : S.Nodup := hsl.nodup hnd
  have hsub' : ∀ x ∈ S, x ∈ (M.filter (fun x => voices.contains x)).eraseDups := by
    intro x hx
    rw [List.mem_eraseDups]
    simp only [List.mem_filter, List.contains_iff_mem]
    exact ⟨hsub x hx, hsl.subset hx⟩
  exact Nat.le_trans (nodup_length_le S _ hSnd hsub') (hbound M hM')

end LitCheck.Theory.Testimony
