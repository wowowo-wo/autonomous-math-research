import R008Compression

namespace Cooling63
variable {V W : Type}

-- Near is reflexive adjacency. The recurrence includes simultaneous
-- propagation *before* the manual choice in each round.
def Cold (E : V → V → Prop) (f : Nat → V) : Nat → V → Prop
  | 0, _ => False
  | i+1, y => y = f i ∨ ∃ x, Cold E f i x ∧ E x y

def Plays (E : V → V → Prop) (q : Nat) (f : Nat → V) : Prop :=
  (∀ j, j+1 < q → ¬ ∃ x, Cold E f j x ∧ E x (f j)) ∧
  (q > 0 → ¬ Cold E f (q-1) (f (q-1)))

def AtMost (E : V → V → Prop) (n : Nat) :=
  ∀ q f, Plays E q f → q ≤ n

-- Recursive characterisation of genuine shortest-path distance.
structure MetricOf (E : V → V → Prop) (d : V → V → Nat) : Prop where
  zero : ∀ x y, d x y = 0 ↔ y = x
  step : ∀ x y k, d x y ≤ k+1 ↔ ∃ z, d x z ≤ k ∧ E z y

variable {E : V → V → Prop} {d : V → V → Nat}

theorem cold_iff (h : MetricOf E d) (f : Nat → V) (t : Nat) (y : V) :
    Cold E f t y ↔ ∃ i, i < t ∧ i + d (f i) y < t := by
  induction t generalizing y with
  | zero => simp [Cold]
  | succ t ih =>
    rw [Cold]
    constructor
    · rintro (e | ⟨z,hz,zy⟩)
      · have := (h.zero (f t) y).mpr e
        exact ⟨t,by omega,by omega⟩
      obtain ⟨i,it,di⟩ := (ih z).mp hz
      have := (h.step (f i) y (t-i-1)).mpr ⟨z,by omega,zy⟩
      exact ⟨i,by omega,by omega⟩
    · rintro ⟨i,it,di⟩
      by_cases e : i=t
      · subst i
        exact Or.inl ((h.zero (f t) y).mp (by omega))
      obtain ⟨z,dz,zy⟩ := (h.step (f i) y (t-i-1)).mp (by omega)
      exact Or.inr ⟨z,(ih z).mpr ⟨i,by omega,by omega⟩,zy⟩

theorem plays_iff (h : MetricOf E d) (q : Nat) (f : Nat → V) :
    Plays E q f ↔ Witness d q f := by
  constructor
  · rintro ⟨leg,warm⟩ i j ij jq
    by_cases last : j=q-1
    · subst j
      apply Nat.lt_of_not_ge
      intro e
      exact warm (by omega) ((cold_iff h _ _ _).mpr ⟨i,ij,by omega⟩)
    apply Nat.lt_of_not_ge
    intro e
    obtain ⟨z,dz,zy⟩ := (h.step (f i) (f j) (j-i-1)).mp (by omega)
    exact leg j (by omega) ⟨z,(cold_iff h _ _ _).mpr ⟨i,ij,by omega⟩,zy⟩
  · intro w
    constructor
    · rintro j jq ⟨z,hz,zy⟩
      obtain ⟨i,ij,di⟩ := (cold_iff h _ _ _).mp hz
      have := (h.step (f i) (f j) (j-i-1)).mpr ⟨z,by omega,zy⟩
      have := w i j ij (by omega)
      omega
    · intro qp cold
      obtain ⟨i,ij,di⟩ := (cold_iff h _ _ _).mp cold
      have := w i (q-1) ij (by omega)
      omega

theorem upper_iff (h : MetricOf E d) (n : Nat) : AtMost E n ↔ Upper d n := by
  unfold AtMost Upper
  simp only [plays_iff h]

variable (G : Space V)

def Near (x y : V) := G.d x y ≤ 1

def Shortest := MetricOf (Near G) G.d

def ProductNear (H : W → W → Prop) (x y : V × W) :=
  G.d x.1 y.1 = 1 ∨ (x.1 = y.1 ∧ (x.2 = y.2 ∨ H x.2 y.2))

variable [DecidableEq V] [DecidableEq W] (H : W → W → Prop) [DecidableRel H]

theorem lex_formula (x y : V × W) (k : Nat) :
    lex G H x y ≤ k ↔ G.d x.1 y.1 ≤ k ∧
      (x.1 = y.1 → 2 ≤ k ∨ (1 ≤ k ∧ H x.2 y.2) ∨ x.2 = y.2) := by
  by_cases e : x.1 = y.1
  · by_cases e2 : x.2 = y.2
    · simp [lex,e,e2,G.self]
    by_cases h : H x.2 y.2
    · simp [lex,e,e2,G.self,h]; omega
    · simp [lex,e,e2,G.self,h]
  · simp [lex,e]

theorem productMetric (geo : Shortest G) :
    MetricOf (ProductNear G H) (lex G H) := by
  constructor
  · intro x y
    rw [← Nat.le_zero, lex_formula]
    constructor
    · rintro ⟨a,b⟩
      have e := (geo.zero x.1 y.1).mp (by omega)
      exact Prod.ext e (by have := b e.symm; simp at this; exact this.symm)
    · rintro rfl
      simp [G.self]
  intro x y k
  rw [lex_formula]
  constructor
  · rintro ⟨a,b⟩
    by_cases eq : x.1=y.1
    · rcases b eq with two | ⟨_,h⟩ | h
      · obtain ⟨z,hz⟩ := G.neighbor x.1
        refine ⟨(z,x.2), (lex_formula G H _ _ _).mpr ?_, Or.inl ?_⟩
        · change G.d x.1 z ≤ k ∧ _
          refine ⟨by omega, ?_⟩
          intro e; change x.1=z at e; rw [← e,G.self] at hz; omega
        · change G.d z y.1 = 1
          rw [← eq,G.sym]; exact hz
      · exact ⟨x, by simp [lex], Or.inr ⟨eq,Or.inr h⟩⟩
      · exact ⟨x, by simp [lex], Or.inr ⟨eq,Or.inl h⟩⟩
    obtain ⟨z,hz,zy⟩ := (geo.step _ _ _).mp a
    by_cases e : z = y.1
    · subst z
      exact ⟨y,(lex_formula G H _ _ _).mpr ⟨hz,fun r => False.elim (eq r)⟩,
        Or.inr ⟨rfl, Or.inl rfl⟩⟩
    have := G.sep _ _ e
    unfold Near at zy
    exact ⟨(z,x.2),(lex_formula G H _ _ _).mpr ⟨hz, fun _ => Or.inr (Or.inr rfl)⟩,
      Or.inl (show G.d z y.1 = 1 by omega)⟩
  · rintro ⟨z,dxz,zy⟩
    obtain ⟨u,v⟩ := (lex_formula G H x z k).mp dxz
    refine ⟨(geo.step _ _ _).mpr ⟨z.1,u,?_⟩, ?_⟩
    · unfold Near
      rcases zy with a | ⟨a,_⟩
      · omega
      · rw [a,G.self]; omega
    intro eq
    by_cases two : 2 ≤ k+1
    · exact Or.inl two
    have e := (geo.zero _ _).mp (show G.d x.1 z.1 = 0 by omega)
    have e' : z.2=x.2 := by
      rcases v e.symm with a | ⟨a,_⟩ | a
      · omega
      · omega
      exact a.symm
    have ez : z = x := Prod.ext e e'
    subst z
    rcases zy with a | ⟨_,b | b⟩
    · rw [eq,G.self] at a; omega
    · exact Or.inr (Or.inr b)
    · exact Or.inr (Or.inl ⟨by omega,b⟩)

theorem cooling_product (geo : Shortest G) (tf : TriangleFree G)
    (n : Nat) (up : AtMost (Near G) n) :
    AtMost (ProductNear G H) (4*n/3+1) :=
  (upper_iff (productMetric G H geo) _).mpr
    (lex_upper G H n tf ((upper_iff geo _).mp up))

#print axioms cooling_product
end Cooling63
