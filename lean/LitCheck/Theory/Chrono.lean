/-
  年代学（差分约束）的桥接：把“过了几年”“某人几岁”“谁比谁大几岁”写成差分约束，
  时间上的矛盾 = 约束图里的负环。

  世界 a : Nat → Int 给每个顶点（时间锚点的年份、人物的出生年）一个整数。
  边 (u, v, w) 表示 a v − a u ≤ w。一条陈述是若干条边的合取。

  核证书：一个闭合的边序列（负环），它的每条边或属于硬约束，或属于核里的某条陈述，
  且权重之和 < 0。沿环把 a v − a u 相加，左边伸缩为 0，右边 < 0，矛盾（`chain_le`）。
  核一旦成立，下界、最优、必弃全部沿用 `Repair` 里与逻辑无关的定理。

  为了让内核里的 `decide` 只做 O(log n) 的查找，陈述表 S 与见证世界都写成 Nat 上的函数
  （证书生成器把它们展开成二分 if 树）。
-/
import LitCheck.Theory.Repair

namespace LitCheck.Theory.Chrono
open Repair

/-- (u, v, w)：a v − a u ≤ w。 -/
abbrev Edge := Nat × Nat × Int

def Edge.holds (a : Nat → Int) (e : Edge) : Bool := decide (a e.2.1 - a e.1 ≤ e.2.2)

def AllHold (a : Nat → Int) (es : List Edge) : Bool := es.all (Edge.holds a)

/-- 硬约束：边表 B 全部成立。 -/
def dHard (B : List Edge) (a : Nat → Int) : Prop := AllHold a B = true

instance (B : List Edge) (a : Nat → Int) : Decidable (dHard B a) :=
  inferInstanceAs (Decidable (AllHold a B = true))

/-- 第 i 条软约束（陈述）：它的边全部成立。 -/
def dSat (S : Nat → List Edge) (a : Nat → Int) (i : Nat) : Bool := AllHold a (S i)

/-- 边序列 es 是从 u 走到 v 的路。 -/
def chainB : Nat → List Edge → Nat → Bool
  | u, [], v => u == v
  | u, e :: es, v => e.1 == u && chainB e.2.1 es v

def wsum (es : List Edge) : Int := (es.map (·.2.2)).sum

theorem wsum_cons (e : Edge) (es : List Edge) : wsum (e :: es) = e.2.2 + wsum es := by
  simp [wsum]

/-- 伸缩求和：沿一条路，终点减起点不超过权重之和。 -/
theorem chain_le (a : Nat → Int) : ∀ (u : Nat) (es : List Edge) (v : Nat),
    chainB u es v = true → AllHold a es = true → a v - a u ≤ wsum es
  | u, [], v, h, _ => by
    simp only [chainB, beq_iff_eq] at h
    subst h; simp [wsum]
  | u, e :: es, v, h, ha => by
    simp only [chainB, Bool.and_eq_true, beq_iff_eq] at h
    simp only [AllHold, List.all_cons, Bool.and_eq_true] at ha
    have ih := chain_le a e.2.1 es v h.2 ha.2
    have he : a e.2.1 - a e.1 ≤ e.2.2 := by simpa [Edge.holds] using ha.1
    rw [h.1] at he
    rw [wsum_cons]; omega

/-- 负环上的边不能全部成立。 -/
theorem cycle_unsat (a : Nat → Int) (u : Nat) (es : List Edge)
    (hc : chainB u es u = true) (hneg : wsum es < 0) : AllHold a es = false := by
  cases h : AllHold a es
  · rfl
  · have := chain_le a u es u hc h; omega

theorem holds_of_mem (a : Nat → Int) (es : List Edge) (h : AllHold a es = true)
    (e : Edge) (he : e ∈ es) : e.holds a = true := by
  simp only [AllHold, List.all_eq_true] at h
  exact h e he

/-- 核证书：负环 es 的每条边属于硬约束 B 或核 C 中某条陈述 ⟹ C 是核。 -/
theorem diffCore (B : List Edge) (S : Nat → List Edge) (C : List Nat) (u : Nat) (es : List Edge)
    (hch : chainB u es u = true) (hneg : wsum es < 0)
    (hmem : es.all (fun e => B.contains e || C.any (fun i => (S i).contains e)) = true) :
    IsCore (dHard B) (dSat S) C := by
  intro a ha
  apply Classical.byContradiction
  intro hno
  have hC : ∀ i ∈ C, dSat S a i = true := by
    intro i hi
    cases hs : dSat S a i
    · exact absurd ⟨i, hi, hs⟩ hno
    · rfl
  have hall : AllHold a es = true := by
    simp only [AllHold, List.all_eq_true]
    intro e he
    have hm := (List.all_eq_true.mp hmem) e he
    simp only [Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true] at hm
    rcases hm with hb | ⟨i, hi, hs⟩
    · exact holds_of_mem a B ha e hb
    · exact holds_of_mem a (S i) (hC i hi) e hs
  rw [cycle_unsat a u es hch hneg] at hall
  exact Bool.noConfusion hall

/-- diffCore 的命题形式：成员关系直接作为假设。 -/
theorem diffCore' (B : List Edge) (S : Nat → List Edge) (C : List Nat) (u : Nat) (es : List Edge)
    (hch : chainB u es u = true) (hneg : wsum es < 0)
    (hmem : ∀ e ∈ es, e ∈ B ∨ ∃ i ∈ C, e ∈ S i) :
    IsCore (dHard B) (dSat S) C := by
  intro a ha
  apply Classical.byContradiction
  intro hno
  have hC : ∀ i ∈ C, dSat S a i = true := by
    intro i hi
    cases hs : dSat S a i
    · exact absurd ⟨i, hi, hs⟩ hno
    · rfl
  have hall : AllHold a es = true := by
    simp only [AllHold, List.all_eq_true]
    intro e he
    rcases hmem e he with hb | ⟨i, hi, hs⟩
    · exact holds_of_mem a B ha e hb
    · exact holds_of_mem a (S i) (hC i hi) e hs
  rw [cycle_unsat a u es hch hneg] at hall
  exact Bool.noConfusion hall

/-- 边的出处：硬约束表第 j 条，或第 i 条陈述的第 k 条边。
    证书按出处给环，内核只做下标查找，不再在整张边表里逐条比较。 -/
inductive ERef where
  | h (j : Nat)
  | s (i k : Nat)

def ERef.get (B : List Edge) (S : Nat → List Edge) : ERef → Option Edge
  | .h j => B[j]?
  | .s i k => (S i)[k]?

def ERef.inC (C : List Nat) : ERef → Bool
  | .h _ => true
  | .s i _ => C.contains i

/-- 按出处走环：取边、查首尾相接、累加权重；走完回到 v 且累计 < 0。 -/
def chainIx (B : List Edge) (S : Nat → List Edge) (C : List Nat) :
    Nat → List ERef → Nat → Int → Bool
  | u, [], v, acc => u == v && decide (acc < 0)
  | u, r :: rs, v, acc =>
    match r.get B S with
    | some e => r.inC C && e.1 == u && chainIx B S C e.2.1 rs v (acc + e.2.2)
    | none => false

theorem chainIx_sound (B : List Edge) (S : Nat → List Edge) (C : List Nat) :
    ∀ (u : Nat) (rs : List ERef) (v : Nat) (acc : Int),
    chainIx B S C u rs v acc = true →
    ∃ es : List Edge, chainB u es v = true ∧ acc + wsum es < 0 ∧
      ∀ e ∈ es, e ∈ B ∨ ∃ i ∈ C, e ∈ S i
  | u, [], v, acc, h => by
    simp only [chainIx, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    refine ⟨[], ?_, ?_, ?_⟩
    · simp [chainB, h.1]
    · simp [wsum]; exact h.2
    · simp
  | u, r :: rs, v, acc, h => by
    simp only [chainIx] at h
    split at h
    · rename_i e he
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨hin, hu⟩, hrest⟩ := h
      obtain ⟨es, hc, hs, hm⟩ := chainIx_sound B S C e.2.1 rs v (acc + e.2.2) hrest
      refine ⟨e :: es, ?_, ?_, ?_⟩
      · simp [chainB, hu, hc]
      · rw [wsum_cons]; omega
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with hx | hx
        · subst hx
          cases r with
          | h j =>
            simp only [ERef.get] at he
            exact Or.inl (List.mem_of_getElem? he)
          | s i k =>
            simp only [ERef.get] at he
            simp only [ERef.inC, List.contains_iff_mem] at hin
            exact Or.inr ⟨i, hin, List.mem_of_getElem? he⟩
        · exact hm x hx
    · simp at h

/-- 核证书（下标版）：按出处给出的负环。 -/
theorem diffCoreIx (B : List Edge) (S : Nat → List Edge) (C : List Nat) (u : Nat) (rs : List ERef)
    (h : chainIx B S C u rs u 0 = true) : IsCore (dHard B) (dSat S) C := by
  obtain ⟨es, hc, hs, hm⟩ := chainIx_sound B S C u rs u 0 h
  exact diffCore' B S C u es hc (by omega) hm

theorem dHard_append (B extra : List Edge) (a : Nat → Int) :
    dHard (B ++ extra) a ↔ dHard B a ∧ AllHold a extra = true := by
  simp [dHard, AllHold, List.all_append]

/-- 必弃（差分版）：把第 s 条陈述并入硬约束后块下界 ≥ k+1 ⟹ 每一种最优修复都放弃第 s 条。 -/
theorem forced_blocks_d (n : Nat) (B : List Edge) (S : Nat → List Edge) (k s : Nat)
    (bs : Blocks) (cs : List (List Nat)) (hd : Disjoint (bs.map (·.1)))
    (hb : ∀ b ∈ bs, b.1.Nodup ∧ (∀ c ∈ b.2.1, ∀ x ∈ c, x ∈ b.1) ∧ blockOK b.1 b.2.1 b.2.2 = true)
    (hsub : ∀ b ∈ bs, ∀ c ∈ b.2.1, c ∈ cs)
    (hc : ∀ c ∈ cs, IsCore (dHard (B ++ S s)) (dSat S) c)
    (hr : ∀ c ∈ cs, ∀ i ∈ c, i < n) (hlen : k + 1 ≤ Blocks.total bs) :
    ∀ a, dHard B a → (violated n (dSat S) a).length = k → dSat S a s = false := by
  apply forced n (dHard B) (dSat S) k s
  intro a ha hs
  have hh : dHard (B ++ S s) a := (dHard_append B (S s) a).mpr ⟨ha, hs⟩
  have := lower_bound_blocks n _ _ bs cs hd hb hsub hc hr a hh
  omega

/-- 排除：若再加硬约束 extra 后块下界 ≥ k+1，则每一种最优世界都不满足 extra。
    用于“在一切最优修复里，某人某时的年龄只能取这几个值”。 -/
theorem excluded_blocks (n : Nat) (B extra : List Edge) (S : Nat → List Edge) (k : Nat)
    (bs : Blocks) (cs : List (List Nat)) (hd : Disjoint (bs.map (·.1)))
    (hb : ∀ b ∈ bs, b.1.Nodup ∧ (∀ c ∈ b.2.1, ∀ x ∈ c, x ∈ b.1) ∧ blockOK b.1 b.2.1 b.2.2 = true)
    (hsub : ∀ b ∈ bs, ∀ c ∈ b.2.1, c ∈ cs)
    (hc : ∀ c ∈ cs, IsCore (dHard (B ++ extra)) (dSat S) c)
    (hr : ∀ c ∈ cs, ∀ i ∈ c, i < n) (hlen : k + 1 ≤ Blocks.total bs) :
    ∀ a, dHard B a → (violated n (dSat S) a).length = k → AllHold a extra = false := by
  intro a ha hk
  cases hx : AllHold a extra
  · rfl
  · have hh : dHard (B ++ extra) a := (dHard_append B extra a).mpr ⟨ha, hx⟩
    have := lower_bound_blocks n _ _ bs cs hd hb hsub hc hr a hh
    omega

/-- 可行：给出一个满足硬约束、恰违反 k 条、且满足 extra 的世界。 -/
theorem attained (n : Nat) (B extra : List Edge) (S : Nat → List Edge) (k : Nat) (a0 : Nat → Int)
    (h0 : dHard (B ++ extra) a0) (hk : (violated n (dSat S) a0).length = k) :
    ∃ a, dHard B a ∧ (violated n (dSat S) a).length = k ∧ AllHold a extra = true :=
  ⟨a0, ((dHard_append B extra a0).mp h0).1, hk, ((dHard_append B extra a0).mp h0).2⟩

/-- 一个量 a y − a x 恰为 v 的硬约束。 -/
def fixDiff (x y : Nat) (v : Int) : List Edge := [(x, y, v), (y, x, -v)]

theorem fixDiff_iff (a : Nat → Int) (x y : Nat) (v : Int) :
    AllHold a (fixDiff x y v) = true ↔ a y - a x = v := by
  simp only [fixDiff, AllHold, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    Edge.holds, decide_eq_true_eq]
  omega

theorem fixDiff_false (a : Nat → Int) (x y : Nat) (v : Int) :
    AllHold a (fixDiff x y v) = false → a y - a x ≠ v := by
  intro h he
  rw [(fixDiff_iff a x y v).mpr he] at h
  exact Bool.noConfusion h

/-- 单边 (x, y, w) 不成立 ⟺ a y − a x > w。 -/
theorem single_false (a : Nat → Int) (x y : Nat) (w : Int) :
    AllHold a [(x, y, w)] = false → w < a y - a x := by
  intro h
  simp only [AllHold, List.all_cons, List.all_nil, Bool.and_true, Edge.holds,
    decide_eq_false_iff_not] at h
  omega

/-- lo ≤ a y − a x ≤ hi 的硬约束。 -/
def bandDiff (x y : Nat) (lo hi : Int) : List Edge := [(x, y, hi), (y, x, -lo)]

theorem band_false (a : Nat → Int) (x y : Nat) (lo hi : Int) :
    AllHold a (bandDiff x y lo hi) = false → a y - a x < lo ∨ hi < a y - a x := by
  intro h
  simp only [bandDiff, AllHold, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_false_iff,
    Edge.holds, decide_eq_false_iff_not] at h
  omega

/-- 多加硬约束不破坏核：在更少的世界里，核里照样至少有一条不成立。 -/
theorem core_mono (B extra : List Edge) (S : Nat → List Edge) (C : List Nat)
    (h : IsCore (dHard B) (dSat S) C) : IsCore (dHard (B ++ extra)) (dSat S) C :=
  fun a ha => h a ((dHard_append B extra a).mp ha).1

/-! ## 混合块：canHit 穷举，或分数装箱（线性规划对偶）

  分数装箱：给块里每个核一个权重 w ≥ 0，使每个元素所在各核的权重之和（负载）≤ D。
  任何命中全部核的集合 V 都满足 Σ w ≤ Σ_{x∈V} 负载(x) ≤ |V|·D，
  所以 Σ w > D·(k−1) ⟹ |V| ≥ k。核对只需线性时间，不必穷举。 -/

/-- 元素 x 的负载：含 x 的核的权重之和。 -/
def load (ps : List (List Nat × Nat)) (x : Nat) : Nat :=
  (ps.map (fun p => if p.1.contains x then p.2 else 0)).sum

def lpOK (U : List Nat) (ps : List (List Nat × Nat)) (D k : Nat) : Bool :=
  decide (0 < D) && U.all (fun x => decide (load ps x ≤ D)) && decide (D * k < (ps.map (·.2)).sum + D)

/-- 稀疏权重：(核的下标, 权重)。 -/
def sparsePs (cs : List (List Nat)) (w : List (Nat × Nat)) : List (List Nat × Nat) :=
  w.filterMap (fun p => (cs[p.1]?).map (fun c => (c, p.2)))

/-- 分支树：叶子 lp w 用稀疏装箱权重 w 证明「还要 k 个」；
    内部节点 split x yes no：若 x 在命中集里，yes 证明去掉含 x 的核后还要 k−1 个；
    若 x 不在，no 证明把 x 从各核删去后还要 k 个。 -/
inductive BTree where
  | lp (w : List (Nat × Nat))
  | split (x : Nat) (yes no : BTree)

def BTree.ok (U : List Nat) (D : Nat) : BTree → List (List Nat) → Nat → Bool
  | .lp w, cs, k => lpOK U (sparsePs cs w) D k
  | .split x y n, cs, k =>
    (k == 0 || (U.contains x && y.ok U D (cs.filter (fun c => !c.contains x)) (k - 1))) &&
    n.ok U D (cs.map (fun c => c.filter (fun z => z != x))) k

/-- 块：并 U、块内的核 cs、本块至少要否定的条数 k。核对方式三选一：
    bt = some t ⟹ 分支树 t；否则 w 为空 ⟹ canHit 穷举；否则 ⟹ 分数装箱权重 w（分母 D）。 -/
structure MBlock where
  U : List Nat
  cs : List (List Nat)
  k : Nat
  w : List Nat
  D : Nat
  bt : Option BTree := none

def MBlock.ok (b : MBlock) : Bool :=
  b.cs.all (fun c => c.all b.U.contains) &&
  (match b.bt with
   | some t => t.ok b.U b.D b.cs b.k
   | none => if b.w.isEmpty then blockOK b.U b.cs b.k else lpOK b.U (b.cs.zip b.w) b.D b.k)

theorem sum_map_add (V : List Nat) (f g : Nat → Nat) :
    (V.map (fun x => f x + g x)).sum = (V.map f).sum + (V.map g).sum := by
  induction V with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem le_sum_ite (V : List Nat) (c : List Nat) (w : Nat) (h : ∃ x ∈ V, c.contains x = true) :
    w ≤ (V.map (fun x => if c.contains x then w else 0)).sum := by
  induction V with
  | nil => obtain ⟨x, hx, _⟩ := h; simp at hx
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons]
    obtain ⟨x, hx, hc⟩ := h
    rcases List.mem_cons.mp hx with rfl | hx'
    · rw [if_pos hc]; omega
    · have := ih ⟨x, hx', hc⟩; omega

theorem sum_map_zero (V : List Nat) : (V.map (fun _ => (0 : Nat))).sum = 0 := by
  induction V with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]

theorem weights_le_loads : ∀ (ps : List (List Nat × Nat)) (V : List Nat),
    (∀ p ∈ ps, ∃ x ∈ V, p.1.contains x = true) → (ps.map (·.2)).sum ≤ (V.map (load ps)).sum
  | [], V, _ => by simp only [List.map_nil, List.sum_nil]; exact Nat.zero_le _
  | p :: ps, V, h => by
    have hl : (fun x => load (p :: ps) x) = (fun x => (if p.1.contains x then p.2 else 0) + load ps x) := by
      funext x; simp only [load, List.map_cons, List.sum_cons]
    have e1 : (V.map (load (p :: ps))).sum
        = (V.map (fun x => if p.1.contains x then p.2 else 0)).sum + (V.map (load ps)).sum := by
      rw [show load (p :: ps) = fun x => load (p :: ps) x from rfl, hl, sum_map_add]
    have h1 := le_sum_ite V p.1 p.2 (h p (List.mem_cons_self ..))
    have h2 := weights_le_loads ps V (fun q hq => h q (List.mem_cons_of_mem _ hq))
    simp only [List.map_cons, List.sum_cons]
    omega

theorem loads_le (ps : List (List Nat × Nat)) (D : Nat) : ∀ V : List Nat,
    (∀ x ∈ V, load ps x ≤ D) → (V.map (load ps)).sum ≤ V.length * D
  | [], _ => by simp
  | x :: xs, h => by
    have h1 := h x (List.mem_cons_self ..)
    have h2 := loads_le ps D xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

theorem lp_sound (U : List Nat) (ps : List (List Nat × Nat)) (D k : Nat) (hok : lpOK U ps D k = true)
    (hsub : ∀ p ∈ ps, ∀ x ∈ p.1, x ∈ U) (V : List Nat) (hhit : ∀ p ∈ ps, ∃ x ∈ p.1, x ∈ V) :
    k ≤ (V.filter (fun x => U.contains x)).length := by
  simp only [lpOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨hD, hload⟩, hsum⟩ := hok
  let V' := V.filter (fun x => U.contains x)
  have hhit' : ∀ p ∈ ps, ∃ x ∈ V', p.1.contains x = true := by
    intro p hp
    obtain ⟨x, hx, hxV⟩ := hhit p hp
    refine ⟨x, ?_, List.contains_iff_mem.mpr hx⟩
    simp only [V', List.mem_filter, List.contains_iff_mem]
    exact ⟨hxV, hsub p hp x hx⟩
  have h1 := weights_le_loads ps V' hhit'
  have h2 := loads_le ps D V' (fun x hx => by
    have : x ∈ U := by
      simp only [V', List.mem_filter, List.contains_iff_mem] at hx; exact hx.2
    exact hload x this)
  change k ≤ V'.length
  apply Classical.byContradiction
  intro hlt
  have hk : V'.length + 1 ≤ k := by omega
  have h3 : D * (V'.length + 1) ≤ D * k := Nat.mul_le_mul (Nat.le_refl D) hk
  rw [Nat.mul_succ, Nat.mul_comm D] at h3
  generalize V'.length * D = P at *
  generalize D * k = Q at *
  generalize (ps.map (·.2)).sum = W at *
  omega

theorem MBlock.ok_sub (b : MBlock) (h : b.ok = true) : ∀ c ∈ b.cs, ∀ x ∈ c, x ∈ b.U := by
  simp only [MBlock.ok, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  exact h.1

theorem mem_sparsePs {cs : List (List Nat)} {w : List (Nat × Nat)} {p : List Nat × Nat}
    (h : p ∈ sparsePs cs w) : p.1 ∈ cs := by
  simp only [sparsePs, List.mem_filterMap] at h
  obtain ⟨a, _, ha⟩ := h
  cases hc : cs[a.1]? with
  | none => rw [hc] at ha; simp at ha
  | some c =>
    rw [hc] at ha
    simp only [Option.map_some, Option.some.injEq] at ha
    rw [← ha]
    exact List.mem_of_getElem? hc

/-- 去掉含 x 的核之后，剩下的核都被 (V ∩ U) − {x} 命中。 -/
theorem residual_hit (U : List Nat) (cs : List (List Nat)) (V : List Nat) (x : Nat)
    (hsub : ∀ c ∈ cs, ∀ y ∈ c, y ∈ U) (hhit : ∀ c ∈ cs, ∃ y ∈ c, y ∈ V) :
    ∀ c ∈ cs.filter (fun c => !c.contains x), ∃ y ∈ c, y ∈ (V.filter (fun y => U.contains y)).erase x := by
  intro c hc
  have hcs := (List.mem_filter.mp hc).1
  have hnx : c.contains x = false := by
    have := (List.mem_filter.mp hc).2
    simpa using this
  obtain ⟨y, hy, hyV⟩ := hhit c hcs
  refine ⟨y, hy, ?_⟩
  have hyx : y ≠ x := by
    intro h
    rw [h] at hy
    have := List.contains_iff_mem.mpr hy
    rw [hnx] at this
    exact Bool.noConfusion this
  exact (List.mem_erase_of_ne hyx).mpr
    (List.mem_filter.mpr ⟨hyV, List.contains_iff_mem.mpr (hsub c hcs y hy)⟩)

theorem BTree.sound (U : List Nat) (D : Nat) : ∀ (t : BTree) (cs : List (List Nat)) (k : Nat),
    (∀ c ∈ cs, ∀ x ∈ c, x ∈ U) → t.ok U D cs k = true →
    ∀ V : List Nat, (∀ c ∈ cs, ∃ x ∈ c, x ∈ V) → k ≤ (V.filter (fun x => U.contains x)).length := by
  intro t
  induction t with
  | lp w =>
    intro cs k hsub hok V hhit
    simp only [BTree.ok] at hok
    exact lp_sound U (sparsePs cs w) D k hok
      (fun p hp y hy => hsub p.1 (mem_sparsePs hp) y hy) V
      (fun p hp => hhit p.1 (mem_sparsePs hp))
  | split x y n ihy ihn =>
    intro cs k hsub hok V hhit
    simp only [BTree.ok, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨hy, hn⟩ := hok
    by_cases hxV : x ∈ V
    · rcases hy with h0 | ⟨hxU, hyok⟩
      · rw [h0]; exact Nat.zero_le _
      · let W := V.filter (fun z => U.contains z)
        have hxW : x ∈ W := List.mem_filter.mpr ⟨hxV, hxU⟩
        have hres := ihy (cs.filter (fun c => !c.contains x)) (k - 1)
          (fun d hd z hz => hsub d (List.mem_filter.mp hd).1 z hz) hyok (W.erase x)
          (residual_hit U cs V x hsub hhit)
        have h1 : ((W.erase x).filter (fun z => U.contains z)).length ≤ (W.erase x).length :=
          List.length_filter_le _ _
        have h2 : (W.erase x).length = W.length - 1 := List.length_erase_of_mem hxW
        have h3 : 0 < W.length := List.length_pos_of_mem hxW
        change k ≤ W.length
        omega
    · apply ihn (cs.map (fun c => c.filter (fun z => z != x))) k
        (fun d hd z hz => by
          simp only [List.mem_map] at hd
          obtain ⟨c, hc, rfl⟩ := hd
          exact hsub c hc z (List.mem_filter.mp hz).1) hn V
      intro d hd
      simp only [List.mem_map] at hd
      obtain ⟨c, hc, rfl⟩ := hd
      obtain ⟨z, hz, hzV⟩ := hhit c hc
      refine ⟨z, List.mem_filter.mpr ⟨hz, ?_⟩, hzV⟩
      have : z ≠ x := fun h => hxV (h ▸ hzV)
      simpa using this

theorem mblock_sound (b : MBlock) (h : b.ok = true) (V : List Nat)
    (hhit : ∀ c ∈ b.cs, ∃ x ∈ c, x ∈ V) : b.k ≤ (V.filter (fun x => b.U.contains x)).length := by
  have hsub := b.ok_sub h
  simp only [MBlock.ok, Bool.and_eq_true] at h
  have h2 := h.2
  cases hbt : b.bt with
  | some t =>
    rw [hbt] at h2
    exact BTree.sound b.U b.D t b.cs b.k hsub h2 V hhit
  | none =>
  rw [hbt] at h2
  simp only at h2
  split at h2
  · cases hk : b.k with
    | zero => exact Nat.zero_le _
    | succ k =>
      rw [hk] at h2
      simp only [blockOK, Bool.not_eq_true'] at h2
      apply Classical.byContradiction
      intro hlt
      have hlen : (V.filter (fun x => b.U.contains x)).length ≤ k := by omega
      have := canHit_complete b.cs k [] _ hlen (fun c hc => by
        obtain ⟨x, hx, hxV⟩ := hhit c hc
        refine ⟨x, hx, Or.inr ?_⟩
        simp only [List.mem_filter, List.contains_iff_mem]
        exact ⟨hxV, hsub c hc x hx⟩)
      rw [this] at h2
      exact Bool.noConfusion h2
  · apply lp_sound b.U (b.cs.zip b.w) b.D b.k h2
    · intro p hp x hx
      exact hsub p.1 (List.of_mem_zip hp).1 x hx
    · intro p hp
      exact hhit p.1 (List.of_mem_zip hp).1

theorem mblocks_le : ∀ (bs : List MBlock) (V : List Nat), Disjoint (bs.map (·.U)) →
    bs.all MBlock.ok = true → (∀ b ∈ bs, ∀ c ∈ b.cs, ∃ x ∈ c, x ∈ V) →
    (bs.map (·.k)).sum ≤ V.length
  | [], _, _, _, _ => by simp
  | b :: bs, V, hd, hb, hhit => by
    simp only [List.all_cons, Bool.and_eq_true] at hb
    have h1 := mblock_sound b hb.1 V (hhit b (List.mem_cons_self ..))
    have hsplit := length_split (fun x => b.U.contains x) V
    have hd' := List.pairwise_cons.mp (show Disjoint (b.U :: bs.map (·.U)) by simpa using hd)
    have hball : ∀ b' ∈ bs, b'.ok = true := List.all_eq_true.mp hb.2
    have ih := mblocks_le bs (V.filter (fun x => !b.U.contains x)) hd'.2 hb.2
      (fun b' hb' c hc => by
        obtain ⟨x, hx, hxV⟩ := hhit b' (List.mem_cons_of_mem _ hb') c hc
        refine ⟨x, hx, ?_⟩
        have hxU' : x ∈ b'.U := b'.ok_sub (hball b' hb') c hc x hx
        have hxnot : x ∉ b.U := fun h => hd'.1 b'.U (List.mem_map.mpr ⟨b', hb', rfl⟩) x h hxU'
        simp only [List.mem_filter, Bool.not_eq_true', hxV, true_and]
        cases h : b.U.contains x
        · rfl
        · exact absurd (List.contains_iff_mem.mp h) hxnot)
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    omega

def MBlocks.total (bs : List MBlock) : Nat := (bs.map (·.k)).sum

theorem lower_bound_mblocks (n : Nat) (hard : α → Prop) (sat : α → Nat → Bool) (bs : List MBlock)
    (cs : List (List Nat)) (hd : Disjoint (bs.map (·.U))) (hb : bs.all MBlock.ok = true)
    (hsub : ∀ b ∈ bs, ∀ c ∈ b.cs, c ∈ cs)
    (hc : ∀ c ∈ cs, IsCore hard sat c) (hr : ∀ c ∈ cs, ∀ i ∈ c, i < n) :
    ∀ a, hard a → MBlocks.total bs ≤ (violated n sat a).length := by
  intro a ha
  apply mblocks_le bs _ hd hb
  intro b hbm c hcm
  have hc' := hsub b hbm c hcm
  obtain ⟨i, hi, hsat⟩ := hc c hc' a ha
  refine ⟨i, hi, ?_⟩
  simp only [violated, List.mem_filter, List.mem_range, hsat, Bool.not_false, and_true]
  exact hr c hc' i hi

theorem isMin_of_mblocks (n : Nat) (B : List Edge) (S : Nat → List Edge) (bs : List MBlock)
    (cs : List (List Nat)) (hd : Disjoint (bs.map (·.U))) (hb : bs.all MBlock.ok = true)
    (hsub : ∀ b ∈ bs, ∀ c ∈ b.cs, c ∈ cs)
    (hc : ∀ c ∈ cs, IsCore (dHard B) (dSat S) c) (hr : ∀ c ∈ cs, ∀ i ∈ c, i < n)
    (k : Nat) (hk : MBlocks.total bs = k)
    (a0 : Nat → Int) (h0 : dHard B a0) (hw : (violated n (dSat S) a0).length = k) :
    IsMin n (dHard B) (dSat S) k :=
  ⟨fun a ha => hk ▸ lower_bound_mblocks n _ _ bs cs hd hb hsub hc hr a ha, a0, h0, hw⟩

theorem lb_of_mblocks (n : Nat) (B : List Edge) (S : Nat → List Edge) (bs : List MBlock)
    (cs : List (List Nat)) (hd : Disjoint (bs.map (·.U))) (hb : bs.all MBlock.ok = true)
    (hsub : ∀ b ∈ bs, ∀ c ∈ b.cs, c ∈ cs)
    (hc : ∀ c ∈ cs, IsCore (dHard B) (dSat S) c) (hr : ∀ c ∈ cs, ∀ i ∈ c, i < n)
    (k : Nat) (hk : MBlocks.total bs = k) :
    ∀ a, dHard B a → k ≤ (violated n (dSat S) a).length :=
  fun a ha => hk ▸ lower_bound_mblocks n _ _ bs cs hd hb hsub hc hr a ha

theorem forced_mblocks (n : Nat) (B : List Edge) (S : Nat → List Edge) (k s : Nat)
    (bs : List MBlock) (cs : List (List Nat)) (hd : Disjoint (bs.map (·.U))) (hb : bs.all MBlock.ok = true)
    (hsub : ∀ b ∈ bs, ∀ c ∈ b.cs, c ∈ cs)
    (hc : ∀ c ∈ cs, IsCore (dHard (B ++ S s)) (dSat S) c)
    (hr : ∀ c ∈ cs, ∀ i ∈ c, i < n) (hlen : k + 1 ≤ MBlocks.total bs) :
    ∀ a, dHard B a → (violated n (dSat S) a).length = k → dSat S a s = false := by
  apply forced n (dHard B) (dSat S) k s
  intro a ha hs
  have hh : dHard (B ++ S s) a := (dHard_append B (S s) a).mpr ⟨ha, hs⟩
  have := lower_bound_mblocks n _ _ bs cs hd hb hsub hc hr a hh
  omega

theorem excluded_mblocks (n : Nat) (B extra : List Edge) (S : Nat → List Edge) (k : Nat)
    (bs : List MBlock) (cs : List (List Nat)) (hd : Disjoint (bs.map (·.U))) (hb : bs.all MBlock.ok = true)
    (hsub : ∀ b ∈ bs, ∀ c ∈ b.cs, c ∈ cs)
    (hc : ∀ c ∈ cs, IsCore (dHard (B ++ extra)) (dSat S) c)
    (hr : ∀ c ∈ cs, ∀ i ∈ c, i < n) (hlen : k + 1 ≤ MBlocks.total bs) :
    ∀ a, dHard B a → (violated n (dSat S) a).length = k → AllHold a extra = false := by
  intro a ha hk
  cases hx : AllHold a extra
  · rfl
  · have hh : dHard (B ++ extra) a := (dHard_append B extra a).mpr ⟨ha, hx⟩
    have := lower_bound_mblocks n _ _ bs cs hd hb hsub hc hr a hh
    omega

end LitCheck.Theory.Chrono
