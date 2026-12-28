import FlowSmooth
import FlowConstruct

/-!
# Finite transport in the sup norm

The uniform state budget is independent of the side lengths of the box.
The laws and their couplings are defined for all centers in ambient space.
-/
noncomputable section

namespace FlowLift
open Finset FlowCube FlowSmooth
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {k : ℕ} {η : ℝ}


/-- Number of scale slots assigned to each ordered pair of terminals. -/
def scaleSlots (η : ℝ) : ℕ := ⌊1024/η⌋₊ + 1

/-- Largest absolute grid index allowed in each coordinate. -/
def gridRadius (k : ℕ) (η : ℝ) : ℕ := ⌊128*(k:ℝ)/η^2⌋₊ + 2

def stateCount (k : ℕ) (η : ℝ) : ℕ :=
  k + k*(k*(scaleSlots η * (2*gridRadius k η + 1)^k))

theorem scaleSlots_ok (η : ℝ) : 1024/η < (2:ℝ)^(scaleSlots η) := by
  have h : 1024/η < ↑(scaleSlots η) := by
    simpa only [scaleSlots, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (1024/η)
  exact h.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := scaleSlots η)))

theorem gridRadius_ok (k : ℕ) (η : ℝ) :
    1 / (η^2/(128*k)) + 1/2 ≤ (gridRadius k η : ℝ) := by
  rw [one_div_div]
  unfold gridRadius
  push_cast
  linarith only [Nat.lt_floor_add_one (128*(k:ℝ)/η^2)]

theorem stateCount_le (k : ℕ) (hη : 0 < η) :
    (stateCount k η : ℝ) ≤ (k:ℝ)+k*(k*((1024/η+1)*(2*(128*k/η^2+2)+1)^k)) := by
  have ha : (scaleSlots η : ℝ) ≤ 1024/η + 1 := by
    unfold scaleSlots
    push_cast
    exact add_le_add (Nat.floor_le (by positivity)) le_rfl
  have hb : (gridRadius k η : ℝ) ≤ 128*k/η^2 + 2 := by
    unfold gridRadius
    push_cast
    exact add_le_add (Nat.floor_le (by positivity)) le_rfl
  unfold stateCount
  push_cast
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul ha _ (by positivity) (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  exact add_le_add (mul_le_mul_of_nonneg_left hb (by norm_num)) le_rfl


/-- Test-function version in an arbitrary prescribed bounding box. -/
theorem box_estimate (hk : 0 < k) (hη : 0 < η) (hu : η ≤ 1)
    {P : Finset (Cube k)} (hp : P.Nonempty) (hpk : P.card ≤ k) (l r : Cube k)
    (hbox : ∀ p ∈ P, ∀ i, l i ≤ p i ∧ p i ≤ r i) :
    ∃ S : Finset (Cube k), P ⊆ S ∧ (∀ s ∈ S, ∀ i, l i ≤ s i ∧ s i ≤ r i) ∧
      S.card ≤ stateCount k η ∧
      ∃ μ : Cube k → S → ℝ, (∀ x, ∑ s, μ x s = 1) ∧ (∀ x s, 0 ≤ μ x s) ∧
        (∀ p ∈ P, ∀ s : S, s.val ≠ p → μ p s = 0) ∧
        (∀ x y, estimate (cubePM S) (μ x) (μ y) ((1+η) * dist x y)) := by
  obtain ⟨F,Q,S,hPS,hS,hsize,hr,hfix,hround,hLip⟩ :=
    finite_range hη hu (b := η^2/(128*k)) (by positivity) hp.choose_spec l r hbox
      (scaleSlots_ok η) (gridRadius_ok k η)
  refine ⟨S,hPS,hS,hsize.trans ?_,smooth hη hu hk hp hPS hr hfix hround hLip⟩
  exact Nat.add_le_add hpk (Nat.mul_le_mul hpk (Nat.mul_le_mul hpk le_rfl))

/-- The ambient-space version used for the graph construction. -/
theorem finite_transport (hk : 0 < k) (hη : 0 < η) (hu : η ≤ 1) :
    ∃ N : ℕ, (N:ℝ) ≤ (k:ℝ)+k*(k*((1024/η+1)*(2*(128*k/η^2+2)+1)^k)) ∧
      Transport k η N := by
  refine ⟨stateCount k η, stateCount_le k hη, ?_⟩
  intro P hp hpk
  let l (i : Fin k) := P.inf' hp (fun p => p i)
  let r (i : Fin k) := P.sup' hp (fun p => p i)
  have hbox (p : Cube k) (h : p ∈ P) (i : Fin k) : l i ≤ p i ∧ p i ≤ r i :=
    ⟨inf'_le (fun q => q i) h, le_sup' (fun q => q i) h⟩
  obtain ⟨S,hPS,_,hsize,hμ⟩ := box_estimate hk hη hu hp hpk l r hbox
  exact ⟨S,hPS,hsize,hμ⟩

/-- Finite transport with explicit atom identities and simultaneous
couplings for every pair of centers. -/
theorem finite_transport_box (hk : 0 < k) (hη : 0 < η) (hu : η ≤ 1)
    {P : Finset (Cube k)} (hp : P.Nonempty) (hpk : P.card ≤ k) (l r : Cube k)
    (hbox : ∀ p ∈ P, ∀ i, l i ≤ p i ∧ p i ≤ r i) :
    ∃ S : Finset (Cube k), P ⊆ S ∧ (∀ s ∈ S, ∀ i, l i ≤ s i ∧ s i ≤ r i) ∧
      (S.card:ℝ) ≤ (k:ℝ)+k*(k*((1024/η+1)*(2*(128*k/η^2+2)+1)^k)) ∧
      ∃ μ : Cube k → S → ℝ, (∀ x, ∑ s, μ x s = 1) ∧ (∀ x s, 0 ≤ μ x s) ∧
        (∀ p ∈ P, ∀ s : S, μ p s = point s.val p) ∧
        ∃ γ : Cube k → Cube k → S → S → ℝ, (∀ x y i j, 0 ≤ γ x y i j) ∧
          (∀ x y i, ∑ j, γ x y i j = μ x i) ∧ (∀ x y j, ∑ i, γ x y i j = μ y j) ∧
          (∀ x y, (∑ i, ∑ j, γ x y i j * dist i.val j.val) ≤ (1+η) * dist x y) := by
  classical
  obtain ⟨S,hPS,hS,hsize,μ,hm,hn,hf,he⟩ := box_estimate hk hη hu hp hpk l r hbox
  have : Nonempty S := ⟨⟨_, hPS hp.choose_spec⟩⟩
  refine ⟨S,hPS,hS,(Nat.cast_le.mpr hsize).trans (stateCount_le k hη),μ,hm,hn,?_,?_⟩
  · intro p hpm s
    by_cases ht : s.val = p
    · have h := hm p
      rw [sum_eq_single_of_mem s (mem_univ s)] at h
      · simpa only [point, ht, ite_true] using h
      · intro t _ hts
        exact hf _ hpm t (fun h => hts (Subtype.ext (h.trans ht.symm)))
    · simp only [hf p hpm s ht, point, ite_eq_right (Ne.symm ht)]
  · have aux (x y : Cube k) :=
      coupling_of_estimate (cubePM S) _ _ _ (hm x) (hm y) (hn x) (hn y) (he x y)
    choose γ hγ using aux
    exact ⟨γ, fun x y => (hγ x y).1, fun x y => (hγ x y).2.1,
      fun x y => (hγ x y).2.2.1, fun x y => (hγ x y).2.2.2⟩


/-- In particular the explicit budget has order (Ck/η)^(Ck), with
no dependence on the aspect ratio of the terminal configuration. -/
theorem stateBound_power (hk : 0 < k) (hη : 0 < η) (hu : η ≤ 1) :
    (k:ℝ)+k*(k*((1024/η+1)*(2*(128*k/η^2+2)+1)^k)) ≤
      (2048*k/η:ℝ)^(6*k) := by
  let B : ℝ := 2048*k/η
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hb : 2048*(k:ℝ) ≤ B :=
    (le_div_iff₀ hη).mpr (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hu
        (show (0:ℝ) ≤ 2048*k by positivity))
  have hb' : 2 ≤ B := by linarith only [hk',hb]
  have h1 : 1 ≤ B := by linarith only [hb']
  have h2 : (k:ℝ) ≤ B := by linarith only [hk',hb]
  have h3 : 1024/η+1 ≤ B := by
    unfold B
    rw [← le_sub_iff_add_le, div_le_iff₀ hη, sub_mul, div_mul_cancel₀ _ hη.ne']
    linarith only [hk',hu]
  have h4 : 2*(128*k/η^2+2)+1 ≤ B^2 := by
    unfold B
    rw [div_pow, le_div_iff₀ (by positivity), add_mul, mul_assoc, add_mul,
      div_mul_cancel₀ _ (by positivity)]
    have hη2 : η^2 ≤ 1 := by nlinarith only [hu, hη]
    have hk2 : (k:ℝ) ≤ (k:ℝ)^2 := by nlinarith only [hk']
    linarith only [hη2,hk',hk2]
  have h5 : (k:ℝ)*(k*((1024/η+1)*(2*(128*k/η^2+2)+1)^k)) ≤ B^(3+2*k) := by
    have hb0 : 0 ≤ B := zero_le_one.trans h1
    rw [pow_add, pow_mul, show B^3 = B*(B*B) by ring, mul_assoc B, mul_assoc B]
    apply mul_le_mul h2 _ (by positivity) hb0
    apply mul_le_mul h2 _ (by positivity) hb0
    exact mul_le_mul h3 (pow_le_pow_left₀ (by positivity) h4 _) (by positivity) hb0
  have h6 : (k:ℝ) ≤ B^(3+2*k) := h2.trans (le_self_pow₀ h1 (by omega))
  calc
    _ ≤ B^(3+2*k) + B^(3+2*k) := add_le_add h6 h5
    _ = 2*B^(3+2*k) := by ring
    _ ≤ B*B^(3+2*k) := mul_le_mul_of_nonneg_right hb' (by positivity)
    _ = B^(3+2*k+1) := (pow_succ' _ _).symm
    _ ≤ B^(6*k) := pow_le_pow_right₀ h1 (by omega)


#print axioms scaleSlots_ok
#print axioms gridRadius_ok
#print axioms stateCount_le
#print axioms box_estimate
#print axioms finite_transport
#print axioms finite_transport_box
#print axioms stateBound_power

end FlowLift
