/-
  最少修复（min-repair）：至少要放弃几条陈述，剩下的才能同时成立？

  与具体逻辑无关的框架
    · 世界 a : α（命题赋值、时间轴上的取值……）。
    · 硬约束 hard（物证、作者明言、背景常识）：只考虑满足它的世界。
    · 软约束 0 … n−1（证词里的一条条陈述、一条条时间陈述）：sat a i 表示世界 a 满足第 i 条。
    · 修复代价 = 世界违反的软约束条数 `violated`。

  证书
    · 下界：k 个两两不相交的“核”——每个核里的软约束与硬约束不能同时满足——
      ⟹ 任何世界至少违反 k 条（`lower_bound`）。证明只用一个计数论证：每个核贡献一条被违反的
      约束，核互不相交，所以这些约束互不相同（`hits_le`）。
    · 上界：给出一个恰违反 k 条的见证世界。
    · 两者相等 ⟹ 最少修复数恰为 k（`IsMin`）。
    · 必弃：若再要求保留第 s 条就至少要违反 k+1 条，则第 s 条在每一种最优修复里都被放弃（`forced`）。

  命题证词的桥接 `propCore`：核由穷举核里变量的全部取值来核对（`Testimony.coreUnsat`），
  只需穷举核涉及的变量，而非全部变量。
-/
import LitCheck.Theory.Testimony

namespace LitCheck.Theory.Repair

variable {α : Type}

/-- 世界 a 违反的软约束编号。 -/
def violated (n : Nat) (sat : α → Nat → Bool) (a : α) : List Nat :=
  (List.range n).filter (fun i => !sat a i)

/-- 核：在满足硬约束的任何世界里，C 中至少有一条软约束被违反。 -/
def IsCore (hard : α → Prop) (sat : α → Nat → Bool) (C : List Nat) : Prop :=
  ∀ a, hard a → ∃ i ∈ C, sat a i = false

def Disjoint (cs : List (List Nat)) : Prop :=
  cs.Pairwise (fun c d => ∀ x ∈ c, x ∉ d)

def disjointB : List (List Nat) → Bool
  | [] => true
  | c :: cs => cs.all (fun d => c.all (fun x => !d.contains x)) && disjointB cs

theorem disjoint_of_B : ∀ cs, disjointB cs = true → Disjoint cs
  | [], _ => List.Pairwise.nil
  | c :: cs, h => by
    simp only [disjointB, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
    refine List.Pairwise.cons (fun d hd x hx hxd => ?_) (disjoint_of_B cs h.2)
    have h1 := h.1 d hd x hx
    rw [List.contains_iff_mem.mpr hxd] at h1
    exact Bool.noConfusion h1

/-- 计数引理：互不相交的若干集合各有一个元素落在无重复的 V 中，则 V 至少有那么多元素。 -/
theorem hits_le : ∀ (cs : List (List Nat)) (V : List Nat), V.Nodup → Disjoint cs →
    (∀ c ∈ cs, ∃ x ∈ c, x ∈ V) → cs.length ≤ V.length
  | [], _, _, _, _ => Nat.zero_le _
  | c :: cs, V, hnd, hd, hh => by
    obtain ⟨x, hxc, hxV⟩ := hh c (List.mem_cons_self ..)
    have hd' := List.pairwise_cons.mp hd
    have ih := hits_le cs (V.erase x) (hnd.sublist (List.erase_sublist ..)) hd'.2 (fun c' hc' => by
      obtain ⟨y, hyc, hyV⟩ := hh c' (List.mem_cons_of_mem _ hc')
      have hyx : y ≠ x := fun h => (hd'.1 c' hc' x hxc) (h ▸ hyc)
      exact ⟨y, hyc, (List.mem_erase_of_ne hyx).mpr hyV⟩)
    rw [List.length_erase_of_mem hxV] at ih
    have : 0 < V.length := List.length_pos_of_mem hxV
    simp only [List.length_cons]; omega

theorem violated_nodup (n : Nat) (sat : α → Nat → Bool) (a : α) : (violated n sat a).Nodup :=
  (List.nodup_range).filter _

/-- 下界：k 个互不相交的核 ⟹ 满足硬约束的任何世界至少违反 k 条软约束。 -/
theorem lower_bound (n : Nat) (hard : α → Prop) (sat : α → Nat → Bool) (cs : List (List Nat))
    (hd : Disjoint cs) (hc : ∀ c ∈ cs, IsCore hard sat c) (hr : ∀ c ∈ cs, ∀ i ∈ c, i < n) :
    ∀ a, hard a → cs.length ≤ (violated n sat a).length := by
  intro a ha
  apply hits_le cs _ (violated_nodup n sat a) hd
  intro c hcs
  obtain ⟨i, hi, hsat⟩ := hc c hcs a ha
  refine ⟨i, hi, ?_⟩
  simp only [violated, List.mem_filter, List.mem_range, hsat, Bool.not_false, and_true]
  exact hr c hcs i hi

/-- 最少修复数恰为 k。 -/
def IsMin (n : Nat) (hard : α → Prop) (sat : α → Nat → Bool) (k : Nat) : Prop :=
  (∀ a, hard a → k ≤ (violated n sat a).length) ∧ ∃ a, hard a ∧ (violated n sat a).length = k

/-- 下界与见证相遇 ⟹ 最优。 -/
theorem isMin_of (n : Nat) (hard : α → Prop) (sat : α → Nat → Bool) (cs : List (List Nat))
    (hd : Disjoint cs) (hc : ∀ c ∈ cs, IsCore hard sat c) (hr : ∀ c ∈ cs, ∀ i ∈ c, i < n)
    (a0 : α) (h0 : hard a0) (hk : (violated n sat a0).length = cs.length) :
    IsMin n hard sat cs.length :=
  ⟨lower_bound n hard sat cs hd hc hr, a0, h0, hk⟩

/-- 必弃：若保留第 s 条就至少要违反 k+1 条，则每一种最优修复都放弃第 s 条。 -/
theorem forced (n : Nat) (hard : α → Prop) (sat : α → Nat → Bool) (k s : Nat)
    (hkeep : ∀ a, hard a → sat a s = true → k + 1 ≤ (violated n sat a).length) :
    ∀ a, hard a → (violated n sat a).length = k → sat a s = false := by
  intro a ha hk
  cases hs : sat a s
  · rfl
  · have := hkeep a ha hs; omega

/-- 可保留：给出一个最优且满足第 s 条的见证。 -/
theorem keepable (n : Nat) (hard : α → Prop) (sat : α → Nat → Bool) (k s : Nat) (a : α)
    (ha : hard a) (hk : (violated n sat a).length = k) (hs : sat a s = true) :
    ∃ a, hard a ∧ (violated n sat a).length = k ∧ sat a s = true := ⟨a, ha, hk, hs⟩

/-! ## 块下界：重叠的核

  不相交核只给出“核的个数”这一下界；三个两两相交的核（三角形 {a,b}{a,c}{b,c}）要否定两条，
  却只能挑出一个不相交的核。块下界把核按共享元素分成若干块（各块的并互不相交），
  对每一块穷举它的并 U 的全部子集，核对“命中块内全部核的子集至少有 k 个元素”。
  各块的 k 相加即为下界。-/

/-- 能否在 H 之外再添至多 f 个元素命中 cs 中每个核？分支搜索：取第一个未命中的核，逐个试其元素。 -/
def canHit : Nat → List Nat → List (List Nat) → Bool
  | 0, H, cs => cs.all (fun c => c.any (fun x => H.contains x))
  | f + 1, H, cs =>
    match cs.find? (fun c => !c.any (fun x => H.contains x)) with
    | none => true
    | some c => c.any (fun x => canHit f (x :: H) cs)

/-- 完备性：若真有至多 f 个元素的补充 H' 能与 H 一起命中全部核，搜索必能找到。 -/
theorem canHit_complete (cs : List (List Nat)) : ∀ (f : Nat) (H H' : List Nat), H'.length ≤ f →
    (∀ c ∈ cs, ∃ x ∈ c, x ∈ H ∨ x ∈ H') → canHit f H cs = true
  | 0, H, H', hl, hh => by
    have hnil : H' = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    simp only [canHit, List.all_eq_true, List.any_eq_true, List.contains_iff_mem]
    intro c hc
    obtain ⟨x, hx, hx'⟩ := hh c hc
    rcases hx' with hx' | hx'
    · exact ⟨x, hx, hx'⟩
    · simp at hx'
  | f + 1, H, H', hl, hh => by
    unfold canHit
    cases hfind : cs.find? (fun c => !c.any (fun x => H.contains x)) with
    | none => rfl
    | some c =>
      have hcm : c ∈ cs := List.mem_of_find?_eq_some hfind
      have hcp := List.find?_some hfind
      simp only [Bool.not_eq_true', List.any_eq_false, List.contains_iff_mem] at hcp
      obtain ⟨x, hx, hx'⟩ := hh c hcm
      have hxH' : x ∈ H' := by
        rcases hx' with hx' | hx'
        · exact absurd hx' (by simpa using hcp x hx)
        · exact hx'
      simp only [List.any_eq_true]
      refine ⟨x, hx, canHit_complete cs f (x :: H) (H'.erase x) ?_ ?_⟩
      · rw [List.length_erase_of_mem hxH']; omega
      · intro d hd
        obtain ⟨y, hy, hy'⟩ := hh d hd
        refine ⟨y, hy, ?_⟩
        rcases hy' with hy' | hy'
        · exact Or.inl (List.mem_cons_of_mem _ hy')
        · by_cases hyx : y = x
          · exact Or.inl (hyx ▸ List.mem_cons_self ..)
          · exact Or.inr ((List.mem_erase_of_ne hyx).mpr hy')

/-- 单块检查：不存在少于 k 个元素的命中集（用 `canHit` 搜索核对）。 -/
def blockOK (_U : List Nat) (cs : List (List Nat)) (k : Nat) : Bool :=
  match k with
  | 0 => true
  | k + 1 => !canHit k [] cs

theorem filter_mem_subsetsOf (p : Nat → Bool) : ∀ U : List Nat, U.filter p ∈ Testimony.subsetsOf U
  | [] => by simp [Testimony.subsetsOf]
  | x :: xs => by
    simp only [Testimony.subsetsOf, List.mem_flatMap, List.filter_cons]
    refine ⟨xs.filter p, filter_mem_subsetsOf p xs, ?_⟩
    cases p x <;> simp

theorem block_sound (U : List Nat) (cs : List (List Nat)) (k : Nat) (hU : U.Nodup)
    (hcs : ∀ c ∈ cs, ∀ x ∈ c, x ∈ U) (hok : blockOK U cs k = true)
    (V : List Nat) (hhit : ∀ c ∈ cs, ∃ x ∈ c, x ∈ V) :
    k ≤ (V.filter (fun x => U.contains x)).length := by
  let _ := hU
  cases k with
  | zero => exact Nat.zero_le _
  | succ k =>
    simp only [blockOK, Bool.not_eq_true'] at hok
    apply Classical.byContradiction
    intro hlt
    have hlen : (V.filter (fun x => U.contains x)).length ≤ k := by omega
    have := canHit_complete cs k [] _ hlen (fun c hc => by
      obtain ⟨x, hx, hxV⟩ := hhit c hc
      refine ⟨x, hx, Or.inr ?_⟩
      simp only [List.mem_filter, List.contains_iff_mem]
      exact ⟨hxV, hcs c hc x hx⟩)
    rw [this] at hok
    exact Bool.noConfusion hok

theorem length_split (p : Nat → Bool) : ∀ V : List Nat,
    V.length = (V.filter p).length + (V.filter (fun x => !p x)).length
  | [] => rfl
  | x :: xs => by
    have ih := length_split p xs
    cases h : p x <;> simp [h] <;> omega

/-- 块：(并 U, 块内的核, 本块至少要否定的条数 k)。 -/
abbrev Blocks := List (List Nat × List (List Nat) × Nat)

def Blocks.total (bs : Blocks) : Nat := (bs.map (·.2.2)).sum

theorem blocks_le : ∀ (bs : Blocks) (V : List Nat), Disjoint (bs.map (·.1)) →
    (∀ b ∈ bs, b.1.Nodup ∧ (∀ c ∈ b.2.1, ∀ x ∈ c, x ∈ b.1) ∧ blockOK b.1 b.2.1 b.2.2 = true) →
    (∀ b ∈ bs, ∀ c ∈ b.2.1, ∃ x ∈ c, x ∈ V) →
    Blocks.total bs ≤ V.length
  | [], _, _, _, _ => by simp [Blocks.total]
  | b :: bs, V, hd, hb, hhit => by
    obtain ⟨hU, hcs, hok⟩ := hb b (List.mem_cons_self ..)
    have h1 := block_sound b.1 b.2.1 b.2.2 hU hcs hok V (hhit b (List.mem_cons_self ..))
    have hsplit := length_split (fun x => b.1.contains x) V
    have hd' := List.pairwise_cons.mp (show Disjoint (b.1 :: bs.map (·.1)) by simpa using hd)
    have ih := blocks_le bs (V.filter (fun x => !b.1.contains x)) hd'.2
      (fun b' hb' => hb b' (List.mem_cons_of_mem _ hb'))
      (fun b' hb' c hc => by
        obtain ⟨x, hx, hxV⟩ := hhit b' (List.mem_cons_of_mem _ hb') c hc
        refine ⟨x, hx, ?_⟩
        have hxU' : x ∈ b'.1 := (hb b' (List.mem_cons_of_mem _ hb')).2.1 c hc x hx
        have hxnot : x ∉ b.1 := fun h => hd'.1 b'.1 (List.mem_map.mpr ⟨b', hb', rfl⟩) x h hxU'
        simp only [List.mem_filter, Bool.not_eq_true', hxV, true_and]
        cases h : b.1.contains x
        · rfl
        · exact absurd (List.contains_iff_mem.mp h) hxnot)
    simp only [Blocks.total, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- 块下界：任何满足硬约束的世界至少违反 Σ k 条软约束。 -/
theorem lower_bound_blocks (n : Nat) (hard : α → Prop) (sat : α → Nat → Bool) (bs : Blocks)
    (cs : List (List Nat)) (hd : Disjoint (bs.map (·.1)))
    (hb : ∀ b ∈ bs, b.1.Nodup ∧ (∀ c ∈ b.2.1, ∀ x ∈ c, x ∈ b.1) ∧ blockOK b.1 b.2.1 b.2.2 = true)
    (hsub : ∀ b ∈ bs, ∀ c ∈ b.2.1, c ∈ cs)
    (hc : ∀ c ∈ cs, IsCore hard sat c) (hr : ∀ c ∈ cs, ∀ i ∈ c, i < n) :
    ∀ a, hard a → Blocks.total bs ≤ (violated n sat a).length := by
  intro a ha
  apply blocks_le bs _ hd hb
  intro b hbm c hcm
  have hc' := hsub b hbm c hcm
  obtain ⟨i, hi, hsat⟩ := hc c hc' a ha
  refine ⟨i, hi, ?_⟩
  simp only [violated, List.mem_filter, List.mem_range, hsat, Bool.not_false, and_true]
  exact hr c hc' i hi

theorem isMin_of_blocks (n : Nat) (hard : α → Prop) (sat : α → Nat → Bool) (bs : Blocks)
    (cs : List (List Nat)) (hd : Disjoint (bs.map (·.1)))
    (hb : ∀ b ∈ bs, b.1.Nodup ∧ (∀ c ∈ b.2.1, ∀ x ∈ c, x ∈ b.1) ∧ blockOK b.1 b.2.1 b.2.2 = true)
    (hsub : ∀ b ∈ bs, ∀ c ∈ b.2.1, c ∈ cs)
    (hc : ∀ c ∈ cs, IsCore hard sat c) (hr : ∀ c ∈ cs, ∀ i ∈ c, i < n)
    (k : Nat) (hk : Blocks.total bs = k)
    (a0 : α) (h0 : hard a0) (hw : (violated n sat a0).length = k) :
    IsMin n hard sat k :=
  ⟨fun a ha => hk ▸ lower_bound_blocks n hard sat bs cs hd hb hsub hc hr a ha, a0, h0, hw⟩

/-! ## 命题证词的桥接 -/

open Testimony

/-- 命题模型：硬约束 = 背景子句全真；第 i 条软约束 = 第 i 条陈述的子句全真。 -/
def propHard (B : List Clause) (a : Nat → Bool) : Prop := SatAll a B = true
def propSat (S : List (List Clause)) (a : Nat → Bool) (i : Nat) : Bool := SatAll a (S.getD i [])

instance (B : List Clause) (a : Nat → Bool) : Decidable (propHard B a) :=
  inferInstanceAs (Decidable (SatAll a B = true))

/-- 核证书：背景的一部分 Bc 加上核内陈述，穷举其变量无一世界满足 ⟹ 是核。 -/
theorem propCore (B : List Clause) (S : List (List Clause)) (C : List Nat) (Bc : List Clause)
    (vs : List Nat) (hB : Bc.all (fun c => B.contains c) = true)
    (h : coreUnsat vs (Bc ++ C.flatMap (fun i => S.getD i [])) = true) :
    IsCore (propHard B) (propSat S) C := by
  intro a ha
  apply Classical.byContradiction
  intro hno
  have hall : ∀ i ∈ C, SatAll a (S.getD i []) = true := by
    intro i hi
    cases hs : SatAll a (S.getD i [])
    · exact absurd ⟨i, hi, hs⟩ hno
    · rfl
  have hBc : SatAll a Bc = true :=
    satAll_sub a Bc B (by simpa only [List.all_eq_true, List.contains_iff_mem] using hB) ha
  have hsat : SatAll a (Bc ++ C.flatMap (fun i => S.getD i [])) = true := by
    simp only [SatAll, List.all_eq_true, List.mem_append, List.mem_flatMap] at hBc hall ⊢
    intro c hc
    rcases hc with hc | ⟨i, hi, hc⟩
    · exact hBc c hc
    · exact hall i hi c hc
  rw [coreUnsat_sound vs _ h a] at hsat
  exact Bool.noConfusion hsat

/-- 必弃（命题版）：把第 s 条陈述加进硬约束后，若有 k+1 个不相交核，
    则每一种违反恰 k 条的世界都违反第 s 条。 -/
theorem forced_prop (n : Nat) (B : List Clause) (S : List (List Clause)) (k s : Nat)
    (cs : List (List Nat)) (hd : Disjoint cs)
    (hc : ∀ c ∈ cs, IsCore (propHard (B ++ S.getD s [])) (propSat S) c)
    (hr : ∀ c ∈ cs, ∀ i ∈ c, i < n) (hlen : cs.length = k + 1) :
    ∀ a, propHard B a → (violated n (propSat S) a).length = k → propSat S a s = false := by
  apply forced n (propHard B) (propSat S) k s
  intro a ha hs
  have hh : propHard (B ++ S.getD s []) a := by
    unfold propHard at ha ⊢
    unfold propSat at hs
    simp only [SatAll, List.all_append, Bool.and_eq_true] at ha hs ⊢
    exact ⟨ha, hs⟩
  have := lower_bound n _ _ cs hd hc hr a hh
  omega

/-- 必弃（块版）。 -/
theorem forced_blocks (n : Nat) (B : List Clause) (S : List (List Clause)) (k s : Nat)
    (bs : Blocks) (cs : List (List Nat)) (hd : Disjoint (bs.map (·.1)))
    (hb : ∀ b ∈ bs, b.1.Nodup ∧ (∀ c ∈ b.2.1, ∀ x ∈ c, x ∈ b.1) ∧ blockOK b.1 b.2.1 b.2.2 = true)
    (hsub : ∀ b ∈ bs, ∀ c ∈ b.2.1, c ∈ cs)
    (hc : ∀ c ∈ cs, IsCore (propHard (B ++ S.getD s [])) (propSat S) c)
    (hr : ∀ c ∈ cs, ∀ i ∈ c, i < n) (hlen : k + 1 ≤ Blocks.total bs) :
    ∀ a, propHard B a → (violated n (propSat S) a).length = k → propSat S a s = false := by
  apply forced n (propHard B) (propSat S) k s
  intro a ha hs
  have hh : propHard (B ++ S.getD s []) a := by
    unfold propHard at ha ⊢
    unfold propSat at hs
    simp only [SatAll, List.all_append, Bool.and_eq_true] at ha hs ⊢
    exact ⟨ha, hs⟩
  have := lower_bound_blocks n _ _ bs cs hd hb hsub hc hr a hh
  omega

/-- 在硬约束上再加若干子句（假设、保留某条陈述）。 -/
theorem propCore_extra (B extra : List Clause) (S : List (List Clause)) (C : List Nat)
    (Bc : List Clause) (vs : List Nat) (hB : Bc.all (fun c => (B ++ extra).contains c) = true)
    (h : coreUnsat vs (Bc ++ C.flatMap (fun i => S.getD i [])) = true) :
    IsCore (propHard (B ++ extra)) (propSat S) C :=
  propCore (B ++ extra) S C Bc vs hB h

end LitCheck.Theory.Repair
