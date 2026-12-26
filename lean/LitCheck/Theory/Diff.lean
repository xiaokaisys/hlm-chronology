/-
  差分约束的形式理论。时间线（K3）的每个结论都由本文件的定理担保：
    · 文本的时间陈述 → 差分约束（`TClaim.encode`），编码正确性 `encode_correct`；
    · “一致”的结论附带见证（每个事件一个日期），`satB_sound`：核对通过 ⇒ 全部约束成立；
    · “矛盾”的结论附带负权环，`NegCycle.valid_sound`：核对通过 ⇒ 不存在任何满足全部约束的日期；
    · `certify` 的返回类型里携带证明：程序只能经由这两条定理给出结论（证明在运行时被擦除，
      但类型检查保证了不存在绕过定理的代码路径）。
  求解器（Bellman-Ford）本身不需要被信任：它只负责“找”证书，证书由上面的定理核对。
-/
namespace LitCheck.Theory

/-! ## 约束与满足 -/

/-- 差分约束：x_v − x_u ≤ w。 -/
structure DC where
  u : Nat
  v : Nat
  w : Int
  deriving Repr, DecidableEq, Inhabited

def DC.holds (x : Nat → Int) (c : DC) : Prop := x c.v - x c.u ≤ c.w

instance (x : Nat → Int) (c : DC) : Decidable (c.holds x) :=
  inferInstanceAs (Decidable (x c.v - x c.u ≤ c.w))

def Sat (cs : List DC) (x : Nat → Int) : Prop := ∀ c ∈ cs, c.holds x

def Satisfiable (cs : List DC) : Prop := ∃ x, Sat cs x

theorem sat_append {x : Nat → Int} {as bs : List DC} : Sat (as ++ bs) x ↔ Sat as x ∧ Sat bs x := by
  simp only [Sat, List.mem_append]
  constructor
  · intro h; exact ⟨fun c hc => h c (Or.inl hc), fun c hc => h c (Or.inr hc)⟩
  · intro ⟨ha, hb⟩ c hc
    cases hc with
    | inl h => exact ha c h
    | inr h => exact hb c h

/-- 单调性：约束越多越难满足。矛盾在添加约束后保持（“加料不能消除矛盾”）。 -/
theorem unsat_mono {as bs : List DC} (hsub : ∀ c ∈ as, c ∈ bs) :
    ¬ Satisfiable as → ¬ Satisfiable bs := by
  intro h ⟨x, hx⟩
  exact h ⟨x, fun c hc => hx c (hsub c hc)⟩

/-! ## 负权环：矛盾的证书 -/

/-- 首尾相接的边序列：从 a 出发，到 b 结束。 -/
def Walk : Nat → List DC → Nat → Prop
  | a, [], b => a = b
  | a, c :: cs, b => c.u = a ∧ Walk c.v cs b

def wsum : List DC → Int
  | [] => 0
  | c :: cs => c.w + wsum cs

/-- 沿路径累加：每条边都成立时，终点与起点之差不超过路径总权。 -/
theorem walk_bound (x : Nat → Int) : ∀ (p : List DC) (a b : Nat),
    Walk a p b → (∀ c ∈ p, c.holds x) → x b - x a ≤ wsum p
  | [], a, b, h, _ => by
    simp only [Walk] at h
    subst h
    simp [wsum]
  | c :: cs, a, b, h, hs => by
    obtain ⟨hu, hw⟩ := h
    have ih := walk_bound x cs c.v b hw (fun d hd => hs d (List.mem_cons_of_mem _ hd))
    have hc := hs c (by simp)
    simp only [DC.holds] at hc
    simp only [wsum]
    subst hu
    omega

/-- 负权环定理：若约束组中存在总权为负的环，则约束组不可满足。 -/
theorem negCycle_unsat (cs : List DC) (a : Nat) (p : List DC)
    (hw : Walk a p a) (hneg : wsum p < 0) (hsub : ∀ c ∈ p, c ∈ cs) : ¬ Satisfiable cs := by
  intro ⟨x, hx⟩
  have := walk_bound x p a a hw (fun c hc => hx c (hsub c hc))
  omega

def walkB : Nat → List DC → Nat → Bool
  | a, [], b => a == b
  | a, c :: cs, b => c.u == a && walkB c.v cs b

theorem walkB_sound : ∀ (p : List DC) (a b : Nat), walkB a p b = true → Walk a p b
  | [], a, b, h => by
    simp only [walkB, beq_iff_eq] at h
    exact h
  | c :: cs, a, b, h => by
    simp only [walkB, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1, walkB_sound cs c.v b h.2⟩

structure NegCycle where
  start : Nat
  edges : List DC
  deriving Repr, Inhabited

/-- 证书核对器：只做三件简单的事——首尾相接、总权为负、每条边都是原约束。 -/
def NegCycle.valid (cs : List DC) (k : NegCycle) : Bool :=
  walkB k.start k.edges k.start && decide (wsum k.edges < 0) && k.edges.all (fun c => cs.contains c)

theorem NegCycle.valid_sound (cs : List DC) (k : NegCycle) (h : k.valid cs = true) :
    ¬ Satisfiable cs := by
  simp only [NegCycle.valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hw, hneg⟩, hsub⟩ := h
  exact negCycle_unsat cs k.start k.edges (walkB_sound _ _ _ hw) hneg
    (fun c hc => by simpa using hsub c hc)

/-! ## 见证：一致的证书 -/

def asgn (xs : List Int) : Nat → Int := fun i => xs.getD i 0

def satB (cs : List DC) (x : Nat → Int) : Bool := cs.all fun c => decide (c.holds x)

theorem satB_iff (cs : List DC) (x : Nat → Int) : satB cs x = true ↔ Sat cs x := by
  simp only [satB, List.all_eq_true, decide_eq_true_eq, Sat]

theorem satB_sound (cs : List DC) (x : Nat → Int) (h : satB cs x = true) : Sat cs x :=
  (satB_iff cs x).mp h

/-! ## 带证明的判定 -/

/-- 判定结果的类型本身携带证明：`sat` 必附“见证满足全部约束”，`unsat` 必附“不可满足”。 -/
inductive Verdict (cs : List DC) where
  | sat (xs : List Int) (proof : Sat cs (asgn xs))
  | unsat (k : NegCycle) (proof : ¬ Satisfiable cs)
  | unknown

/-- 求解器给出候选证书，经核对后才升格为带证明的结论；核对不过则只能返回 `unknown`。 -/
def certify (cs : List DC) (cand : Except NegCycle (List Int)) : Verdict cs :=
  match cand with
  | .ok xs => if h : satB cs (asgn xs) = true then .sat xs (satB_sound cs _ h) else .unknown
  | .error k => if h : k.valid cs = true then .unsat k (k.valid_sound cs h) else .unknown

/-! ## 求解器（不需信任）：Bellman-Ford，n 个结点从 0 距离出发（等价于虚拟源点） -/

def relaxRound (cs : Array DC) (st : Array Int × Array (Option Nat) × Option Nat) :
    Array Int × Array (Option Nat) × Option Nat := Id.run do
  let (d0, p0, _) := st
  let mut dist := d0
  let mut pred := p0
  let mut last : Option Nat := none
  for i in [0:cs.size] do
    let e := cs[i]!
    if dist[e.u]! + e.w < dist[e.v]! then
      dist := dist.set! e.v (dist[e.u]! + e.w)
      pred := pred.set! e.v (some i)
      last := some e.v
  return (dist, pred, last)

def solve (n : Nat) (csl : List DC) : Except NegCycle (List Int) := Id.run do
  let cs := csl.toArray
  let mut st : Array Int × Array (Option Nat) × Option Nat := (Array.replicate n 0, Array.replicate n none, none)
  for _ in [0:n + 1] do
    st := relaxRound cs st
    if st.2.2.isNone then break
  let (dist, pred, last) := st
  match last with
  | none => return .ok dist.toList
  | some v0 =>
    let mut x := v0
    for _ in [0:n] do
      match pred[x]! with
      | some i => x := cs[i]!.u
      | none => pure ()
    let start := x
    let mut cur := start
    let mut es : List DC := []
    for _ in [0:n + 1] do
      match pred[cur]! with
      | some i =>
        es := cs[i]! :: es
        cur := cs[i]!.u
        if cur == start then break
      | none => break
    return .error { start := start, edges := es }

/-- 端到端：返回值的每一个“结论”都是定理。 -/
def decideSat (n : Nat) (cs : List DC) : Verdict cs := certify cs (solve n cs)

/-! ## 文本时间陈述的语义 -/

/-- 文本中的一条时间陈述：after − before ∈ [lo, hi]（单位：天；hi 缺省 = 无上限）。 -/
structure TClaim where
  before : Nat
  after : Nat
  lo : Int
  hi : Option Int
  deriving Repr, DecidableEq, Inhabited

def TClaim.holds (x : Nat → Int) (c : TClaim) : Prop :=
  c.lo ≤ x c.after - x c.before ∧ ∀ h, c.hi = some h → x c.after - x c.before ≤ h

def TClaim.encode (c : TClaim) : List DC :=
  ⟨c.after, c.before, -c.lo⟩ :: (match c.hi with
    | some h => [⟨c.before, c.after, h⟩]
    | none => [])

/-- 编码正确性：差分约束成立 ⇔ 时间陈述按其字面意义成立。 -/
theorem encode_correct (x : Nat → Int) (c : TClaim) : Sat c.encode x ↔ c.holds x := by
  rcases c with ⟨b, a, lo, hi⟩
  cases hi with
  | none =>
    simp only [Sat, TClaim.encode, TClaim.holds, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq, DC.holds, reduceCtorEq, false_implies, implies_true, and_true]
    omega
  | some h =>
    simp only [Sat, TClaim.encode, TClaim.holds, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, DC.holds, Option.some.injEq]
    constructor
    · intro ⟨h1, h2⟩
      refine ⟨by omega, ?_⟩
      intro k hk; subst hk; omega
    · intro ⟨h1, h2⟩
      exact ⟨by omega, by have := h2 h rfl; omega⟩

def encodeAll (cs : List TClaim) : List DC := cs.flatMap TClaim.encode

theorem encodeAll_correct (x : Nat → Int) (cs : List TClaim) :
    Sat (encodeAll cs) x ↔ ∀ c ∈ cs, c.holds x := by
  constructor
  · intro h c hc
    exact (encode_correct x c).mp (fun d hd => h d (List.mem_flatMap.mpr ⟨c, hc, hd⟩))
  · intro h d hd
    obtain ⟨c, hc, hd'⟩ := List.mem_flatMap.mp hd
    exact (encode_correct x c).mpr (h c hc) d hd'

/-- 叙事时间线的语义一致性：存在一种给事件指派日期的方式，使文本的全部时间陈述同时成立。 -/
def Consistent (cs : List TClaim) : Prop := ∃ x : Nat → Int, ∀ c ∈ cs, c.holds x

theorem consistent_of_witness (cs : List TClaim) (xs : List Int)
    (h : satB (encodeAll cs) (asgn xs) = true) : Consistent cs :=
  ⟨asgn xs, (encodeAll_correct _ cs).mp (satB_sound _ _ h)⟩

theorem inconsistent_of_cycle (cs : List TClaim) (k : NegCycle)
    (h : k.valid (encodeAll cs) = true) : ¬ Consistent cs := by
  intro ⟨x, hx⟩
  exact k.valid_sound _ h ⟨x, (encodeAll_correct x cs).mpr hx⟩

end LitCheck.Theory
