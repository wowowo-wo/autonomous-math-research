import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace RankFour.Signed

variable {K : Type} [Field K] {d : ℕ}

-- Use a cycle on the largest even initial segment, fixing any last index.
def step (i : Fin d) : Fin d :=
  ⟨if i.val ≥ 2*(d/2) then i.val else if i.val+1 < 2*(d/2) then i.val+1 else 0,
    by split_ifs <;> omega⟩

def back (i : Fin d) : Fin d :=
  ⟨if i.val ≥ 2*(d/2) then i.val else if i.val = 0 then 2*(d/2)-1 else i.val-1,
    by split_ifs <;> omega⟩

def order (i : Fin d) : Fin d :=
  ⟨if i.val ≥ 2*(d/2) then i.val else if i.val % 2 = 0 then i.val/2 else d/2+i.val/2,
    by split_ifs <;> omega⟩

def undo (i : Fin d) : Fin d :=
  ⟨if i.val ≥ 2*(d/2) then i.val else if i.val < d/2 then 2*i.val else 2*(i.val-d/2)+1,
    by split_ifs <;> omega⟩

def perm (p q : Fin d → Fin d) (h : ∀ i, q (p i) = i) :
    (Module.End K (Fin d → K))ˣ :=
  let X : Module.End K (Fin d → K) := LinearMap.pi fun i => LinearMap.proj (p i)
  let Y : Module.End K (Fin d → K) := LinearMap.pi fun i => LinearMap.proj (q i)
  have e : X * Y = 1 := by
    apply LinearMap.ext
    intro x
    funext i
    exact congrArg x (h i)
  ⟨X, Y, e, mul_eq_one_comm.mp e⟩

def cycle : (Module.End K (Fin d → K))ˣ :=
  perm step back (by
    intro i
    apply Fin.ext
    simp only [back, step]
    (repeat' split) <;> omega)

def reorder : (Module.End K (Fin d → K))ˣ :=
  perm order undo (by
    intro i
    apply Fin.ext
    simp only [order, undo]
    (repeat' split) <;> omega)

def alt : Module.End K (Fin d → K) :=
  LinearMap.pi fun i => if i.val % 2 = 0 then LinearMap.proj i else -LinearMap.proj i

theorem alt_apply (x : Fin d → K) (i : Fin d) :
    alt x i = if i.val % 2 = 0 then x i else -x i := by
  simp only [alt, LinearMap.pi_apply]
  split <;> rfl

def signs : (Module.End K (Fin d → K))ˣ :=
  have e : (alt : Module.End K (Fin d → K)) * alt = 1 := by
    apply LinearMap.ext
    intro x
    funext i
    change alt (alt x) i = x i
    simp only [alt_apply]
    split <;> simp
  ⟨alt, alt, e, e⟩

private theorem line_bound (T : Module.End K (Fin d → K)) (v : Fin d → K)
    (h : ∀ x, ∃ c : K, ∀ i, T x i = c * v i) :
    Module.finrank K (LinearMap.range T) ≤ 1 := by
  have le : LinearMap.range T ≤ Submodule.span K {v} := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨c, hc⟩ := h x
    exact Submodule.mem_span_singleton.mpr ⟨c, (funext hc).symm⟩
  exact (Submodule.finrank_mono le).trans (by
    simpa using finrank_span_le_card (R := K) ({v} : Set (Fin d → K)))

private theorem step_parity (i : Fin d) :
    (step i).val % 2 = if i.val ≥ 2*(d/2) then i.val % 2 else 1 - i.val % 2 := by
  simp only [step]
  (repeat' split) <;> omega

private theorem twice_parity (i : Fin d) :
    (step (step i)).val % 2 = i.val % 2 := by
  rw [step_parity, step_parity]
  simp only [step]
  (repeat' split) <;> omega

private theorem two_cuts [NeZero d] (x : Fin d → K) (i : Fin d) :
    x (step (order i)) - x (order (step (step i))) =
      (x ⟨d/2, by have := NeZero.ne d; omega⟩ - x 0) *
      (if i.val+2 = 2*(d/2) then 1 else if i.val+1 = 2*(d/2) then -1 else 0) := by
  split
  · rename_i hi
    rw [mul_one]
    congr 2 <;> apply Fin.ext <;> simp only [step, order, Fin.val_zero] <;>
      (repeat' split) <;> omega
  split
  · rename_i hi
    rw [mul_neg_one, neg_sub]
    congr 2 <;> apply Fin.ext <;> simp only [step, order, Fin.val_zero] <;>
      (repeat' split) <;> omega
  rw [mul_zero, sub_eq_zero]
  apply congrArg x
  apply Fin.ext
  simp only [step, order]
  (repeat' split) <;> omega

private def swap (i : Fin d) : Fin d :=
  ⟨if i.val+2 = 2*(d/2) then i.val+1 else if i.val+1 = 2*(d/2) then i.val-1 else i.val,
    by split_ifs <;> omega⟩

private theorem swap_twice (i : Fin d) : swap (swap i) = i := by
  apply Fin.ext
  simp only [swap]
  (repeat' split) <;> omega

private theorem two_step (i : Fin d) :
    (step (step i)).val = if i.val ≥ 2*(d/2) then i.val else
      if i.val+2 < 2*(d/2) then i.val+2 else i.val+2-2*(d/2) := by
  simp only [step]
  (repeat' split) <;> omega

private theorem cut_swap (i : Fin d) :
    step (order i) = order (step (step (swap i))) := by
  apply Fin.ext
  simp only [order]
  simp only [two_step, swap]
  simp only [step]
  (repeat' split) <;> omega

private theorem switch_cycle :
    let A := (cycle : (Module.End K (Fin d → K))ˣ)
    let C := (reorder : (Module.End K (Fin d → K))ˣ)
    (C * A / (A * A * C)) ^ 2 = 1 := by
  intro A C
  let P : (Module.End K (Fin d → K))ˣ := perm swap swap swap_twice
  have e : C * A / (A * A * C) = P := by
    apply div_eq_iff_eq_mul.mpr
    apply Units.ext
    apply LinearMap.ext
    intro x
    funext i
    exact congrArg x (cut_swap i)
  rw [e, pow_two]
  apply Units.ext
  exact P.mul_inv

private theorem switch_sign :
    let A := (cycle : (Module.End K (Fin d → K))ˣ)
    let B := (signs : (Module.End K (Fin d → K))ˣ)
    (A * B / (B * A)) ^ 2 = 1 := by
  intro A B
  let T : Module.End K (Fin d → K) := LinearMap.pi fun i =>
    if i.val ≥ 2*(d/2) then LinearMap.proj i else -LinearMap.proj i
  have ht (x : Fin d → K) (i : Fin d) :
      T x i = if i.val ≥ 2*(d/2) then x i else -x i := by
    simp only [T, LinearMap.pi_apply]
    split <;> rfl
  have h : T * T = 1 := by
    apply LinearMap.ext
    intro x
    funext i
    change T (T x) i = x i
    rw [ht, ht]
    split <;> simp
  let P : (Module.End K (Fin d → K))ˣ := ⟨T, T, h, h⟩
  have e : A * B / (B * A) = P := by
    apply div_eq_iff_eq_mul.mpr
    apply Units.ext
    apply LinearMap.ext
    intro x
    funext i
    change alt x (step i) = T (alt fun j => x (step j)) i
    rw [ht, alt_apply, alt_apply, step_parity]
    split_ifs <;> first | rfl | omega | simp
  rw [e, pow_two]
  exact Units.ext h

/-- The cyclic shift, alternating signs and parity reordering are all invertible.
The two cuts made by reordering contribute opposite rows, hence a single defect. -/
theorem shiftWitness_in (K : Type) [Field K] (d : ℕ) [NeZero d]
    (H : Subgroup (Module.End K (Fin d → K))ˣ)
    (hA : cycle ∈ H) (hB : signs ∈ H) (hC : reorder ∈ H) :
    ∃ A B C : (Module.End K (Fin d → K))ˣ, A ∈ H ∧ B ∈ H ∧ C ∈ H ∧
      Module.finrank K (LinearMap.range (↑(C * A) - ↑(A * A * C) :
        Module.End K (Fin d → K))) ≤ 1 ∧
      B * (A * A) = A * A * B ∧
      Module.finrank K (LinearMap.range (↑(A * B) + ↑(B * A) :
        Module.End K (Fin d → K))) ≤ 1 ∧
      (C * A / (A * A * C)) ^ 2 = 1 ∧ (A * B / (B * A)) ^ 2 = 1 := by
  refine ⟨cycle, signs, reorder, hA, hB, hC, ?_, ?_, ?_, switch_cycle, switch_sign⟩
  · apply line_bound _ (fun i => if i.val+2 = 2*(d/2) then 1 else
        if i.val+1 = 2*(d/2) then -1 else 0)
    intro x
    exact ⟨_, two_cuts x⟩
  · apply Units.ext
    apply LinearMap.ext
    intro x
    funext i
    change alt (fun j => x (step (step j))) i = alt x (step (step i))
    rw [alt_apply, alt_apply, twice_parity]
  · apply line_bound _ (fun i => if i.val ≥ 2*(d/2) then 1 else 0)
    intro x
    refine ⟨x ⟨d-1, by have := NeZero.ne d; omega⟩ + x ⟨d-1, by have := NeZero.ne d; omega⟩, ?_⟩
    intro i
    change alt x (step i) + alt (fun j => x (step j)) i = _
    rw [alt_apply, alt_apply, step_parity]
    by_cases h : i.val ≥ 2*(d/2)
    · have hi : i.val % 2 = 0 := by omega
      have he : step i = ⟨d-1, by omega⟩ := by
        apply Fin.ext
        simp only [step, ite_eq_left h]
        omega
      simp [h, hi, he]
    · simp only [ite_eq_right h, mul_zero]
      split_ifs <;> first | omega | simp

theorem shiftWitness (K : Type) [Field K] (d : ℕ) [NeZero d] :
    ∃ A B C : (Module.End K (Fin d → K))ˣ,
      Module.finrank K (LinearMap.range (↑(C * A) - ↑(A * A * C) :
        Module.End K (Fin d → K))) ≤ 1 ∧
      B * (A * A) = A * A * B ∧
      Module.finrank K (LinearMap.range (↑(A * B) + ↑(B * A) :
        Module.End K (Fin d → K))) ≤ 1 ∧
      (C * A / (A * A * C)) ^ 2 = 1 ∧ (A * B / (B * A)) ^ 2 = 1 := by
  obtain ⟨A, B, C, _, _, _, h⟩ := shiftWitness_in K d ⊤ (by simp) (by simp) (by simp)
  exact ⟨A, B, C, h⟩

end RankFour.Signed
