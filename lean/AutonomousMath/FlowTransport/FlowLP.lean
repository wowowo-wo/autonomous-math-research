import FlowSelection

/-! Rational constraint matrices for the metric optimization problems. -/
namespace FlowLP
open Finset FlowLift
variable {A V E D : Type}

def unit [DecidableEq D] (i j : D) : ℚ := if i = j then 1 else 0

noncomputable def dot [Fintype D] (c : D → ℚ) (x : D → ℝ) :=
  ∑ j, (c j : ℝ) * x j

theorem unit_dot [Fintype D] [DecidableEq D] (i : D) (x : D → ℝ) :
    dot (unit i) x = x i := by simp [dot, unit, apply_ite Rat.cast, ite_mul]

theorem sub_dot [Fintype D] (c d : D → ℚ) (x : D → ℝ) :
    dot (c - d) x = dot c x - dot d x := by
  simp [dot, sub_mul, sum_sub_distrib]

theorem neg_dot [Fintype D] (c : D → ℚ) (x : D → ℝ) :
    dot (-c) x = -dot c x := by simp [dot]

abbrev Row (V : Type) := (V × V) ⊕ V ⊕ (V × V) ⊕ (V × V × V)

variable [DecidableEq V]

def row : Row V → V × V → ℚ
  | .inl p => -unit p
  | .inr (.inl v) => unit (v,v)
  | .inr (.inr (.inl (v,w))) => unit (v,w) - unit (w,v)
  | .inr (.inr (.inr (v,w,z))) => unit (v,z) - unit (v,w) - unit (w,z)

omit [DecidableEq V] in
theorem shape [Fintype V] :
    Fintype.card (V × V) = Fintype.card V ^ 2 ∧
    Fintype.card (Row V) =
      Fintype.card V ^ 3 + 2 * Fintype.card V ^ 2 + Fintype.card V := by
  simp only [Row, Fintype.card_sum, Fintype.card_prod]
  constructor <;> ring

variable [Fintype V]
theorem cone (x : V × V → ℝ) :
    (∀ i, dot (row i) x ≤ 0) ↔ ∃ r : PM V, ∀ a b, r.d a b = x (a,b) := by
  constructor
  · intro h
    have nn (v w : V) : 0 ≤ x (v,w) := by
      simpa [row, neg_dot, unit_dot] using h (.inl (v,w))
    have le (v w : V) : x (v,w) ≤ x (w,v) := by
      simpa [row, sub_dot, unit_dot] using h (.inr (.inr (.inl (v,w))))
    refine ⟨⟨fun v w => x (v,w), nn, ?_, fun v w => (le v w).antisymm (le w v),
      ?_⟩, fun _ _ => rfl⟩
    · intro v
      refine le_antisymm ?_ (nn v v)
      simpa [row, unit_dot] using h (.inr (.inl v))
    intro v w z
    have ht := h (.inr (.inr (.inr (v,w,z))))
    simp only [row, sub_dot, unit_dot] at ht
    linarith
  rintro ⟨r, he⟩ (p|v|⟨v,w⟩|⟨v,w,z⟩)
  · obtain ⟨v,w⟩ := p
    simpa [row, neg_dot, unit_dot, ← he] using r.nn v w
  · simp [row, unit_dot, ← he, r.diag]
  · simp [row, sub_dot, unit_dot, ← he, r.symm v w]
  · simp only [row, sub_dot, unit_dot, ← he]
    linarith [r.tri v w z]

def collect [Fintype D] (w : D → ℚ) (f : D → V × V) (j : V × V) : ℚ :=
  ∑ i, w i * unit (f i) j

theorem collect_dot [Fintype D] (w : D → ℚ) (f : D → V × V) (x : V × V → ℝ) :
    dot (collect w f) x = ∑ i, (w i : ℝ) * x (f i) := by
  have cast_sum (f : D → ℚ) : (↑(∑ i, f i) : ℝ) = ∑ i, (f i : ℝ) := map_sum (Rat.castHom ℝ) f univ
  simp only [dot, collect, cast_sum, Rat.cast_mul, sum_mul, mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum]
  exact sum_congr rfl fun i _ => congrArg ((w i : ℝ) * ·) (unit_dot _ x)

variable [Fintype E] (G : Graph A V E) (q : E → ℚ)

def matrix : Row V ⊕ Unit → V × V → ℚ :=
  Sum.elim row (fun _ => collect q (fun e => (G.src e, G.dst e)))

def rhs : Row V ⊕ Unit → ℚ := Sum.elim (fun _ => 0) (fun _ => 1)

theorem unit_ball (hq : ∀ e, G.cap e = (q e : ℝ)) (x : V × V → ℝ) :
    (∀ i, dot (matrix G q i) x ≤ (rhs i : ℝ)) ↔
      ∃ r : PM V, (∀ a b, r.d a b = x (a,b)) ∧ cost G r ≤ 1 := by
  constructor
  · intro h
    obtain ⟨r,hr⟩ := (cone x).mp (fun i => by simpa [matrix,rhs] using h (.inl i))
    exact ⟨r,hr,by simpa [matrix,rhs,collect_dot,cost,hq,hr] using h (.inr ())⟩
  rintro ⟨r,hr,hc⟩ (i|_)
  · simpa [matrix,rhs] using (cone x).mpr ⟨r,hr⟩ i
  simpa [matrix,rhs,collect_dot,cost,hq,hr] using hc

variable [Fintype A]

def objective (y : A → A → ℚ) : V × V → ℚ :=
  collect (fun p : A × A => y p.1 p.2) (fun p => (G.label p.1, G.label p.2))

omit [Fintype E] in
theorem objective_eq (y : A → A → ℚ) (x : V × V → ℝ) (r : PM V)
    (hr : ∀ a b, r.d a b = x (a,b)) :
    dot (objective G y) x = bill G (fun a b => (y a b : ℝ)) r := by
  simp only [objective, collect_dot, Fintype.sum_prod_type, bill, hr]

/-- A feasible optimizer with value above the threshold gives the exact
greedy step used by the packing proof. The budget rows never depend on y. -/
theorem greedy_step (hi : Function.Injective G.label) (hc : ∀ x y, (G.network hi).Linked x y)
    (a : A) (hq : ∀ e, G.cap e = (q e : ℝ)) (y : A → A → ℚ)
    (hy : ∀ i j, 0 ≤ y i j) (x : V × V → ℝ)
    (hx : ∀ i, dot (matrix G q i) x ≤ (rhs i : ℝ))
    (ho : ∀ z, (∀ i, dot (matrix G q i) z ≤ (rhs i : ℝ)) →
        dot (objective G y) z ≤ dot (objective G y) x)
    {η : ℝ} (hη : 0 < η) (hv : 1 + η < dot (objective G y) x)
    (hcuts : ∀ b, FlowTrim.pairing (fun i j => (y i j : ℝ)) (fun i j =>
      ((G.network hi).phi (FlowTrim.cut b))⁻¹ * FlowTrim.cut b i j) ≤ 1) :
    ∃ s : FlowSelection.Step G hi η,
      (∀ i j, s.y i j = (y i j : ℝ)) ∧ (∀ i j, s.d.d i j = x (i,j)) := by
  obtain ⟨d, hd, hu⟩ := (unit_ball G q hq x).mp hx
  let w : A → A → ℝ := fun i j => y i j
  rw [objective_eq G y x d hd] at hv
  have hm (r : FlowTrim.DistFn A) (hr : FlowTrim.IsPseudo r)
      (ht : (G.network hi).phi r ≤ 1) : FlowTrim.pairing w r ≤ bill G w d := by
    obtain ⟨u, hu', hc'⟩ := G.extend_minimum hi hc a hr
    let z : V × V → ℝ := fun p => u.d p.1 p.2
    have he := ho z ((unit_ball G q hq z).mpr ⟨u, fun _ _ => rfl, hc'.trans_le ht⟩)
    rw [objective_eq G y x d hd, objective_eq G y z u (fun _ _ => rfl)] at he
    simpa only [FlowTrim.pairing, w, bill, hu'] using he
  have hp := (G.network hi).phi_le_cost ((G.network hi).restrict_extends d.isPseudo)
  have h1 := (G.network hi).maximizer_cost_one a w (d.isPseudo.pull G.label)
    (hp.trans hu) hm ((show 0 < 1 + η by linarith).trans hv)
  have heq : cost G d = 1 := hu.antisymm (h1.ge.trans hp)
  exact ⟨⟨w,d,fun i j => Rat.cast_nonneg.mpr (hy i j),heq,hm,hv,hcuts⟩,
    fun _ _ => rfl, hd⟩

#print axioms shape
#print axioms unit_ball
#print axioms greedy_step
end FlowLP
