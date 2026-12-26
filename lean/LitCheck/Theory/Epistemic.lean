/-
  叙事认识论的形式理论：谁在什么时候知道什么，读者在读到哪里时知道什么。
  在这个结构上，经典叙事学概念获得可判定的定义：
    · 越知（knowledge leak）     ：人物用到了他无从得知的事；
    · 戏剧反讽（dramatic irony） ：读者已知、在场行事者不知、且事关此事；
    · 越权（paralepsis, Genette）：聚焦规约之外的内心直述；
    · 感知越界                   ：内聚焦段落叙述了聚焦者不在场的事；
    · 误导与意外（surprise, Sternberg）：读者获知真值之前，文本给出过相反的断言。
  每个概念都有：命题定义（Prop）、判定程序（Bool）、二者等价的定理（`…B_iff`）。
  所以程序报告的每个实例都满足定义（可靠），满足定义的实例都会被报告（完备）——相对于标注。
  模型是以自然数编号的抽象结构；前端把 JSON 标注翻译成它。
-/
namespace LitCheck.Theory

inductive Truth where
  | tt | ff | undetermined
  deriving DecidableEq, Repr, Inhabited

inductive Stance where
  | affirm | deny | ask
  deriving DecidableEq, Repr, Inhabited

/-- 命题（关于故事世界的一个事实）。 -/
structure EProp where
  truth : Truth                 -- 故事世界中的真值（由叙述者或可信来源确立；undetermined = 文本不裁决）
  about : List Nat              -- 利害相关者：其不知情会构成反讽的人
  holders : List Nat            -- 天然知情者（如行为者本人知道自己的意图）
  readerAt : Option Nat         -- 读者最早能获知真值的段落
  when : Option Nat             -- 命题所关涉的故事时间
  deriving Repr, Inhabited, DecidableEq

/-- 事件（叙述层的发生）。 -/
structure EEvent where
  para : Nat
  t : Nat
  actors : List Nat
  involved : List Nat           -- 行动者、提及者、地点
  witnesses : List Nat          -- 在场感知者
  uses : List Nat               -- 行动者依之行事的命题
  reveals : List Nat            -- 在场者由此亲见的命题
  narrated : Bool               -- 出自叙述者之声（而非人物转述）
  deriving Repr, Inhabited, DecidableEq

/-- 话语或心理（人物说出、想到、感到的内容）。 -/
structure EClaim where
  speaker : Nat
  prop : Option Nat
  stance : Stance
  mental : Bool                 -- 内心（想、感、知）而非言语
  para : Nat
  t : Nat
  hearers : List Nat
  sincere : Option Bool
  hedged : Bool                 -- 原文在该句用了“似乎/仿佛/大约…”等揣测标记（由前端从文本机械判定）
  credible : Bool               -- 读者有理由采信：出自可信来源，或内聚焦中聚焦者本人的心思
  deriving Repr, Inhabited, DecidableEq

structure ELearn where
  who : Nat
  prop : Nat
  t : Nat
  deriving Repr, Inhabited, DecidableEq

inductive FMode where
  | internal (who : Nat) | external | zero
  deriving DecidableEq, Repr, Inhabited

/-- 聚焦段：第 lo–hi 段的聚焦方式（Genette：内聚焦 / 外聚焦 / 零聚焦）。 -/
structure ESeg where
  lo : Nat
  hi : Nat
  mode : FMode
  deriving Repr, Inhabited, DecidableEq

structure EModel where
  props : List EProp := []
  events : List EEvent := []
  claims : List EClaim := []
  learns : List ELearn := []
  segs : List ESeg := []
  knowers : List Nat := []      -- 世界规则：文本确立的“超常知者”（无需交代来源）
  deriving Repr, Inhabited

/-! ## 获知途径 -/

/-- 人物 c 在故事时间 t 时对命题 p 有获知途径：
    超常知者；天然知情；标注的获知；亲见揭示 p 的事件；听到他人断言 p。 -/
def HasAccess (m : EModel) (c p t : Nat) : Prop :=
  c ∈ m.knowers ∨
  (∃ q, m.props[p]? = some q ∧ c ∈ q.holders) ∨
  (∃ l ∈ m.learns, l.who = c ∧ l.prop = p ∧ l.t ≤ t) ∨
  (∃ e ∈ m.events, c ∈ e.witnesses ∧ p ∈ e.reveals ∧ e.t ≤ t) ∨
  (∃ k ∈ m.claims, c ∈ k.hearers ∧ k.prop = some p ∧ k.stance = .affirm ∧ k.t ≤ t)

def holdsB (m : EModel) (c p : Nat) : Bool :=
  match m.props[p]? with
  | some q => q.holders.contains c
  | none => false

def hasAccessB (m : EModel) (c p t : Nat) : Bool :=
  m.knowers.contains c ||
  holdsB m c p ||
  m.learns.any (fun l => l.who == c && l.prop == p && decide (l.t ≤ t)) ||
  m.events.any (fun e => e.witnesses.contains c && e.reveals.contains p && decide (e.t ≤ t)) ||
  m.claims.any (fun k => k.hearers.contains c && k.prop == some p && k.stance == .affirm && decide (k.t ≤ t))

theorem holdsB_iff (m : EModel) (c p : Nat) :
    holdsB m c p = true ↔ ∃ q, m.props[p]? = some q ∧ c ∈ q.holders := by
  unfold holdsB
  cases h : m.props[p]? with
  | none => simp
  | some q => simp

theorem hasAccessB_iff (m : EModel) (c p t : Nat) : hasAccessB m c p t = true ↔ HasAccess m c p t := by
  unfold hasAccessB HasAccess
  simp only [Bool.or_eq_true, List.contains_iff_mem, holdsB_iff, List.any_eq_true,
    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, or_assoc, and_assoc]

/-- 认知单调：模型中没有遗忘，早先能知道的，后来也能知道。 -/
theorem access_mono (m : EModel) (c p t t' : Nat) (h : HasAccess m c p t) (ht : t ≤ t') :
    HasAccess m c p t' := by
  rcases h with h | h | ⟨l, hl, h1, h2, h3⟩ | ⟨e, he, h1, h2, h3⟩ | ⟨k, hk, h1, h2, h3, h4⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ⟨l, hl, h1, h2, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e, he, h1, h2, by omega⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, hk, h1, h2, h3, by omega⟩)))

/-! ## 越知 -/

def isTrueB (m : EModel) (p : Nat) : Bool :=
  match m.props[p]? with
  | some q => q.truth == .tt
  | none => false

/-- 命题关涉的时间不晚于 t（否则断言它是“预言”，不需要获知途径）。 -/
def notFutureB (m : EModel) (p t : Nat) : Bool :=
  match m.props[p]? with
  | some q => match q.when with
    | some w => decide (w ≤ t)
    | none => true
  | none => true

/-- “用到”的全部实例 (人物, 命题, 故事时间)：
    事件行动者依命题行事；或人物真诚地断言一个已经成立的真命题（展示了他的知识）。 -/
def useList (m : EModel) : List (Nat × Nat × Nat) :=
  m.events.flatMap (fun e => e.actors.flatMap (fun c => e.uses.map (fun p => (c, p, e.t)))) ++
  m.claims.filterMap (fun k =>
    match k.prop with
    | some p =>
      if k.stance == .affirm && k.sincere != some false && isTrueB m p && notFutureB m p k.t
      then some (k.speaker, p, k.t) else none
    | none => none)

/-- 越知：人物在 t 时用到命题 p，而此前没有任何获知途径。 -/
def Leak (m : EModel) (x : Nat × Nat × Nat) : Prop :=
  x ∈ useList m ∧ ¬ HasAccess m x.1 x.2.1 x.2.2

def detectLeaks (m : EModel) : List (Nat × Nat × Nat) :=
  (useList m).filter (fun x => !hasAccessB m x.1 x.2.1 x.2.2)

theorem mem_detectLeaks (m : EModel) (x : Nat × Nat × Nat) : x ∈ detectLeaks m ↔ Leak m x := by
  unfold detectLeaks Leak
  rw [List.mem_filter, ← hasAccessB_iff]
  simp

/-! ## 戏剧反讽 -/

/-- 戏剧反讽：叙述到事件 i（第 e.para 段）时，读者已能知道真命题 p，
    而在场行事、且与 p 利害相关的人物 c 在当时对 p 没有获知途径。 -/
def Irony (m : EModel) (i c p : Nat) : Prop :=
  ∃ e q, m.events[i]? = some e ∧ m.props[p]? = some q ∧ q.truth = .tt ∧ c ∈ e.actors ∧
    (∃ r, q.readerAt = some r ∧ r ≤ e.para) ∧ ¬ HasAccess m c p e.t ∧ c ∈ q.about

def readerKnowsByB (q : EProp) (n : Nat) : Bool :=
  match q.readerAt with
  | some r => decide (r ≤ n)
  | none => false

theorem readerKnowsByB_iff (q : EProp) (n : Nat) :
    readerKnowsByB q n = true ↔ ∃ r, q.readerAt = some r ∧ r ≤ n := by
  unfold readerKnowsByB
  cases q.readerAt <;> simp

def ironyB (m : EModel) (i c p : Nat) : Bool :=
  match m.events[i]?, m.props[p]? with
  | some e, some q =>
    q.truth == .tt && e.actors.contains c && readerKnowsByB q e.para &&
    !hasAccessB m c p e.t && q.about.contains c
  | _, _ => false

theorem ironyB_iff (m : EModel) (i c p : Nat) : ironyB m i c p = true ↔ Irony m i c p := by
  unfold ironyB Irony
  cases he : m.events[i]? with
  | none => simp
  | some e =>
    cases hq : m.props[p]? with
    | none => simp
    | some q =>
      simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, readerKnowsByB_iff,
        Bool.not_eq_true', List.any_eq_true, Option.some.injEq, exists_and_left, exists_eq_left']
      constructor
      · intro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
        refine ⟨h1, h2, h3, ?_, h5⟩
        intro ha; rw [← hasAccessB_iff] at ha; simp_all
      · intro ⟨h1, h2, h3, h4, h5⟩
        refine ⟨⟨⟨⟨h1, h2⟩, h3⟩, ?_⟩, h5⟩
        cases hb : hasAccessB m c p e.t
        · rfl
        · exact absurd ((hasAccessB_iff m c p e.t).mp hb) h4

/-- 全部反讽实例：枚举 (事件, 行动者, 命题)。 -/
def detectIrony (m : EModel) : List (Nat × Nat × Nat) :=
  (List.range m.events.length).flatMap fun i =>
    match m.events[i]? with
    | some e => e.actors.flatMap fun c =>
        (List.range m.props.length).filterMap fun p =>
          if ironyB m i c p then some (i, c, p) else none
    | none => []

theorem detectIrony_sound (m : EModel) (i c p : Nat) (h : (i, c, p) ∈ detectIrony m) :
    Irony m i c p := by
  unfold detectIrony at h
  simp only [List.mem_flatMap, List.mem_range] at h
  obtain ⟨i', _, h⟩ := h
  cases he : m.events[i']? with
  | none => simp [he] at h
  | some e =>
    simp only [he, List.mem_flatMap, List.mem_filterMap, List.mem_range] at h
    obtain ⟨c', _, p', _, h⟩ := h
    split at h
    · rename_i hb
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact (ironyB_iff m i' c' p').mp hb
    · simp at h

theorem detectIrony_complete (m : EModel) (i c p : Nat) (h : Irony m i c p) :
    (i, c, p) ∈ detectIrony m := by
  have hb := (ironyB_iff m i c p).mpr h
  obtain ⟨e, q, he, hq, _, hc, _⟩ := h
  unfold detectIrony
  simp only [List.mem_flatMap, List.mem_range]
  refine ⟨i, (List.getElem?_eq_some_iff.mp he).1, ?_⟩
  simp only [he, List.mem_flatMap, List.mem_filterMap, List.mem_range]
  exact ⟨c, hc, p, (List.getElem?_eq_some_iff.mp hq).1, by simp [hb]⟩

/-! ## 聚焦：越权与感知越界 -/

def inSeg (s : ESeg) (n : Nat) : Bool := decide (s.lo ≤ n) && decide (n ≤ s.hi)

/-- 聚焦段 s 不允许直述 c 的内心：外聚焦段不允许任何人，内聚焦段只允许聚焦者本人。 -/
def forbidsMind (s : ESeg) (c : Nat) : Bool :=
  match s.mode with
  | .external => true
  | .internal f => f != c
  | .zero => false

/-- 越权（Genette 的 paralepsis）：在聚焦规约不允许的位置，未加揣测标记地直述某人的内心。 -/
def Paralepsis (m : EModel) (k : Nat) : Prop :=
  ∃ cl, m.claims[k]? = some cl ∧ cl.mental = true ∧ cl.hedged = false ∧
    ∃ s ∈ m.segs, inSeg s cl.para = true ∧ forbidsMind s cl.speaker = true

def paralepsisB (m : EModel) (k : Nat) : Bool :=
  match m.claims[k]? with
  | some cl => cl.mental && !cl.hedged && m.segs.any (fun s => inSeg s cl.para && forbidsMind s cl.speaker)
  | none => false

theorem paralepsisB_iff (m : EModel) (k : Nat) : paralepsisB m k = true ↔ Paralepsis m k := by
  unfold paralepsisB Paralepsis
  cases h : m.claims[k]? with
  | none => simp
  | some cl =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, Option.some.injEq,
      exists_eq_left', and_assoc]

/-- 感知越界：内聚焦段中，叙述者之声叙述了聚焦者不在场（未感知）的事件。 -/
def PerceptBreach (m : EModel) (i : Nat) : Prop :=
  ∃ e, m.events[i]? = some e ∧ e.narrated = true ∧
    ∃ s ∈ m.segs, inSeg s e.para = true ∧ ∃ f, s.mode = .internal f ∧ f ∉ e.witnesses

def focalAbsentB (s : ESeg) (e : EEvent) : Bool :=
  match s.mode with
  | .internal f => !e.witnesses.contains f
  | _ => false

theorem focalAbsentB_iff (s : ESeg) (e : EEvent) :
    focalAbsentB s e = true ↔ ∃ f, s.mode = .internal f ∧ f ∉ e.witnesses := by
  unfold focalAbsentB
  cases s.mode <;> simp

def perceptBreachB (m : EModel) (i : Nat) : Bool :=
  match m.events[i]? with
  | some e => e.narrated && m.segs.any (fun s => inSeg s e.para && focalAbsentB s e)
  | none => false

theorem perceptBreachB_iff (m : EModel) (i : Nat) : perceptBreachB m i = true ↔ PerceptBreach m i := by
  unfold perceptBreachB PerceptBreach
  cases h : m.events[i]? with
  | none => simp
  | some e =>
    simp only [Bool.and_eq_true, List.any_eq_true, focalAbsentB_iff, Option.some.injEq,
      exists_eq_left']

/-! ## 误导与意外（Sternberg） -/

/-- 断言与真值相反。 -/
def contraryB (q : EProp) (cl : EClaim) : Bool :=
  (q.truth == .tt && cl.stance == .deny) || (q.truth == .ff && cl.stance == .affirm)

/-- 误导：在读者获知 p 的真值之前，一个读者有理由采信的声音（第 k 条话语/心理）
    断言了与真值相反的内容。暴君的念头不会误导读者，母亲的预言会。 -/
def Misleads (m : EModel) (p k : Nat) : Prop :=
  ∃ q cl, m.props[p]? = some q ∧ m.claims[k]? = some cl ∧ cl.prop = some p ∧ cl.credible = true ∧
    contraryB q cl = true ∧ ∃ r, q.readerAt = some r ∧ cl.para < r

def misleadsB (m : EModel) (p k : Nat) : Bool :=
  match m.props[p]?, m.claims[k]? with
  | some q, some cl =>
    cl.prop == some p && cl.credible && contraryB q cl &&
      (match q.readerAt with
       | some r => decide (cl.para < r)
       | none => false)
  | _, _ => false

theorem misleadsB_iff (m : EModel) (p k : Nat) : misleadsB m p k = true ↔ Misleads m p k := by
  unfold misleadsB Misleads
  cases hq : m.props[p]? with
  | none => simp
  | some q =>
    cases hc : m.claims[k]? with
    | none => simp
    | some cl =>
      cases hr : q.readerAt with
      | none => simp [hr]
      | some r => simp [hr, and_assoc]

/-- 意外：读者曾被误导，而后真值揭晓。 -/
def Surprise (m : EModel) (p : Nat) : Prop := ∃ k, Misleads m p k

def surpriseB (m : EModel) (p : Nat) : Bool :=
  (List.range m.claims.length).any (fun k => misleadsB m p k)

theorem surpriseB_iff (m : EModel) (p : Nat) : surpriseB m p = true ↔ Surprise m p := by
  unfold surpriseB Surprise
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · intro ⟨k, _, h⟩; exact ⟨k, (misleadsB_iff m p k).mp h⟩
  · intro ⟨k, h⟩
    refine ⟨k, ?_, (misleadsB_iff m p k).mpr h⟩
    obtain ⟨_, cl, _, hc, _⟩ := h
    exact (List.getElem?_eq_some_iff.mp hc).1

/-! ## 内心的可及性 -/

/-- 不透明：全篇对人物 c 的一切内心表述都带揣测标记——叙述者从不直接进入其内心。 -/
def Opaque (m : EModel) (c : Nat) : Prop :=
  ∀ cl ∈ m.claims, cl.speaker = c → cl.mental = true → cl.hedged = true

def opaqueB (m : EModel) (c : Nat) : Bool :=
  m.claims.all (fun cl => !(cl.speaker == c && cl.mental) || cl.hedged)

theorem opaqueB_iff (m : EModel) (c : Nat) : opaqueB m c = true ↔ Opaque m c := by
  unfold opaqueB Opaque
  simp only [List.all_eq_true]
  constructor
  · intro h cl hcl hs hm
    have := h cl hcl
    simp [hs, hm] at this
    exact this
  · intro h cl hcl
    by_cases hs : cl.speaker = c
    · by_cases hm : cl.mental = true
      · simp [h cl hcl hs hm]
      · simp [hs, hm]
    · simp [hs]

end LitCheck.Theory
