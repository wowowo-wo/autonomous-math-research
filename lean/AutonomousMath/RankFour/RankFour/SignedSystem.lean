import RankFour.Exact
import RankFour.SignedShift
import Mathlib.Tactic.FinCases

namespace RankFour.Signed

variable {K E α β : Type} [Field K] [AddCommGroup E] [Module K E]

/-- A true flag asks for the negative identity. -/
def Realizes (W : β → FreeGroup α) (neg : β → Bool) (e : ℕ)
    (v : α → (Module.End K E)ˣ) : Prop :=
  ∀ i, Module.finrank K (LinearMap.range
    (↑(FreeGroup.lift v (W i)) - (if neg i then -1 else 1) : Module.End K E)) ≤ e

theorem exact_iff [FiniteDimensional K E] (W : β → FreeGroup α)
    (neg : β → Bool) (v : α → (Module.End K E)ˣ) :
    Realizes W neg 0 v ↔ ∀ i, (↑(FreeGroup.lift v (W i)) : Module.End K E) =
      (if neg i then -1 else 1) := by
  simp only [Realizes, Nat.le_zero, Submodule.finrank_eq_zero, LinearMap.range_eq_bot,
    sub_eq_zero]

private theorem rank_div (X Y : (Module.End K E)ˣ) [FiniteDimensional K E]
    (s : Module.End K E) (e : ℕ)
    (h : Module.finrank K (LinearMap.range (X.val - s * Y.val)) ≤ e) :
    Module.finrank K (LinearMap.range ((X / Y).val - s)) ≤ e := by
  have eq : (X / Y).val - s = (X.val - s * Y.val) * (Y⁻¹).val := by
    rw [div_eq_mul_inv, Units.val_mul, sub_mul, mul_assoc, Units.mul_inv, mul_one]
  rw [eq]
  exact (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans h

private theorem commute [FiniteDimensional K E] (A B C : (Module.End K E)ˣ)
    (h : C * A = A * A * C) (g : B * (A * A) = A * A * B) : B * A = A * B := by
  have t : C⁻¹ * (A * A) = A * C⁻¹ := by
    rw [← mul_inv_eq_iff_eq_mul.mpr h, ← mul_assoc, inv_mul_cancel_left]
  exact Units.ext (commuteOfSquareConjugate (C⁻¹).val C.val A.val B.val
    C.mul_inv (congrArg Units.val t) (congrArg Units.val g))

private def embed (w : FreeGroup α) : FreeGroup (α ⊕ Fin 3) :=
  FreeGroup.lift (fun i => FreeGroup.of (Sum.inl i)) w

private theorem eval_embed {G : Type} [Group G] (v : α ⊕ Fin 3 → G) (w : FreeGroup α) :
    FreeGroup.lift v (embed w) = FreeGroup.lift (fun i => v (.inl i)) w :=
  FreeGroup.lift_unique ((FreeGroup.lift v).comp
    (FreeGroup.lift fun i => FreeGroup.of (Sum.inl i))) (by intro i; simp)

private theorem eval_one {G : Type} [Group G] (w : FreeGroup α) :
    FreeGroup.lift (fun _ => (1 : G)) w = 1 :=
  (FreeGroup.lift_unique (1 : FreeGroup α →* G) (fun _ => rfl)).symm

/-- Three extra generators and two positive relators suffice. Positive words
are unchanged. A negative equation becomes W · (AB)/(BA) = -I. -/
def switched (W : β → FreeGroup α) (neg : β → Bool) :
    β ⊕ Fin 2 → FreeGroup (α ⊕ Fin 3) :=
  let x (i : Fin 3) : FreeGroup (α ⊕ Fin 3) := FreeGroup.of (.inr i)
  let A := x 0
  let B := x 1
  let C := x 2
  Sum.elim (fun i => if neg i then embed (W i) * (A * B / (B * A)) else embed (W i))
    ![C * A / (A * A * C), B * (A * A) / (A * A * B)]

private def small (X : (Module.End K E)ˣ) (s : Module.End K E) : Prop :=
  Module.finrank K (LinearMap.range (X.val - s)) ≤ 1

private theorem small_one : small (1 : (Module.End K E)ˣ) 1 := by
  unfold small
  rw [Units.val_one, sub_self, LinearMap.range_zero, Submodule.finrank_eq_zero.mpr rfl]
  exact Nat.zero_le _

/-- At every positive size, the switched system admits rank-one errors.
At that same size it admits zero errors exactly when the input system does. -/
theorem amplify_in (W : β → FreeGroup α) (neg : β → Bool)
    (K : Type) [Field K] (d : ℕ) [NeZero d]
    (H : Subgroup (Module.End K (Fin d → K))ˣ)
    (hA : cycle ∈ H) (hB : signs ∈ H) (hC : reorder ∈ H) :
    (∃ v : α ⊕ Fin 3 → (Module.End K (Fin d → K))ˣ, (∀ i, v i ∈ H) ∧
      Realizes (switched W neg) (Sum.elim neg (fun _ => false)) 1 v ∧
      ∀ z, (FreeGroup.lift v (switched W neg z)) ^ 2 = 1) ∧
    ((∃ v : α ⊕ Fin 3 → (Module.End K (Fin d → K))ˣ, (∀ i, v i ∈ H) ∧
      Realizes (switched W neg) (Sum.elim neg (fun _ => false)) 0 v) ↔
     ∃ v : α → (Module.End K (Fin d → K))ˣ, (∀ i, v i ∈ H) ∧ Realizes W neg 0 v) := by
  constructor
  · obtain ⟨A, B, C, a, b, c, ha, hb, hc, he, hf⟩ := shiftWitness_in K d H hA hB hC
    refine ⟨Sum.elim (fun _ => 1) ![A, B, C], ?_, ?_, ?_⟩
    · rintro (i | j)
      · exact H.one_mem
      fin_cases j
      · exact a
      · exact b
      · exact c
    case refine_3 =>
      rintro (i | j)
      · by_cases h : neg i = true <;> simp [switched, h, eval_embed, eval_one, hf]
      · fin_cases j <;> simp [switched, he, hb]
    intro z
    change small (FreeGroup.lift (Sum.elim (fun _ => 1) ![A, B, C]) (switched W neg z))
      (if Sum.elim neg (fun _ => false) z then -1 else 1)
    rcases z with i | j
    · by_cases h : neg i = true
      · simp [switched, h, eval_embed, eval_one]
        have eq : (A * B).val - (-1 : Module.End K (Fin d → K)) * (B * A).val =
            (A * B).val + (B * A).val := by
          exact (congrArg (fun y => (A * B).val - y) (neg_one_mul (B * A).val)).trans
            (sub_neg_eq_add _ _)
        exact rank_div (A * B) (B * A) (-1) 1 (by rw [eq]; exact hc)
      · simp [switched, h, eval_embed, eval_one, small_one]
    · fin_cases j
      · simp [switched]
        exact rank_div (C * A) (A * A * C) 1 1 (by rw [one_mul]; exact ha)
      · simp [switched, hb, small_one]
  constructor
  · rintro ⟨v, mem, hv⟩
    have h := (exact_iff _ _ _).mp hv
    let x (i : Fin 3) := v (.inr i)
    have h₁ : x 2 * x 0 = x 0 * x 0 * x 2 := by
      apply div_eq_one.mp
      apply Units.ext
      simpa [switched, x] using h (.inr 0)
    have h₂ : x 1 * (x 0 * x 0) = x 0 * x 0 * x 1 := by
      apply div_eq_one.mp
      apply Units.ext
      simpa [switched, x] using h (.inr 1)
    have he : v (.inr 1) * v (.inr 0) = v (.inr 0) * v (.inr 1) :=
      commute _ _ _ h₁ h₂
    refine ⟨fun i => v (.inl i), fun i => mem (.inl i), (exact_iff _ _ _).mpr fun i => ?_⟩
    have t := h (.inl i)
    simp only [switched, Sum.elim_inl] at t
    by_cases hi : neg i = true <;> simpa [eval_embed, hi, he] using t
  · rintro ⟨v, mem, hv⟩
    have h := (exact_iff _ _ _).mp hv
    refine ⟨Sum.elim v (fun _ => 1), ?_, (exact_iff _ _ _).mpr ?_⟩
    · rintro (i | j)
      · exact mem i
      · exact H.one_mem
    rintro (i | j)
    · simp only [switched, Sum.elim_inl]
      by_cases hi : neg i = true <;> simpa [eval_embed, hi] using h i
    · fin_cases j <;> simp [switched]

theorem amplify (W : β → FreeGroup α) (neg : β → Bool)
    (K : Type) [Field K] (d : ℕ) [NeZero d] :
    (∃ v : α ⊕ Fin 3 → (Module.End K (Fin d → K))ˣ,
      Realizes (switched W neg) (Sum.elim neg (fun _ => false)) 1 v ∧
      ∀ z, (FreeGroup.lift v (switched W neg z)) ^ 2 = 1) ∧
    ((∃ v : α ⊕ Fin 3 → (Module.End K (Fin d → K))ˣ,
      Realizes (switched W neg) (Sum.elim neg (fun _ => false)) 0 v) ↔
     ∃ v : α → (Module.End K (Fin d → K))ˣ, Realizes W neg 0 v) := by
  simpa using amplify_in W neg K d ⊤ (by simp) (by simp) (by simp)

end RankFour.Signed
