import RootedBallCounts.Dictionary

namespace RootedBallCounts
open Finset
variable {V : Type*} [Fintype V]

/-- A position in this chart could have distance r or r+1 to an eligible
median set. The test uses only the chart dictionary. -/
noncomputable def candidates (D : Finset (V → ℕ)) (r : ℕ) : Finset V := by
  classical
  exact D.biUnion (fun f => univ.filter fun x => f x = r ∨ f x = r+1)

theorem mem_candidates {D : Finset (V → ℕ)} {r : ℕ} {x : V} :
    x ∈ candidates D r ↔ ∃ f ∈ D, f x = r ∨ f x = r+1 := by
  classical
  simp [candidates]

private theorem twice (f : V → ℕ) (A : Finset ℕ) :
    ∑ r ∈ A, (univ.filter fun x => f x = r ∨ f x = r+1).card ≤ 2 * Fintype.card V := by
  classical
  have one (g : V → ℕ) :
      ∑ r ∈ A, (univ.filter fun x => g x = r).card ≤ Fintype.card V := by
    rw [sum_card_fiberwise_eq_card_filter]
    exact card_le_univ _
  have step (r : ℕ) (_ : r ∈ A) :
      (univ.filter fun x => f x = r ∨ f x = r+1).card ≤
      (univ.filter fun x => f x = r).card + (univ.filter fun x => f x - 1 = r).card := by
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro x hx
    simp only [mem_filter,mem_union,mem_univ,true_and] at *
    omega
  refine (sum_le_sum step).trans ?_
  rw [sum_add_distrib,two_mul]
  exact Nat.add_le_add (one f) (one fun x => f x - 1)

theorem candidates_sum (D : Finset (V → ℕ)) (A : Finset ℕ) :
    ∑ r ∈ A, (candidates D r).card ≤ D.card * (2 * Fintype.card V) := by
  classical
  unfold candidates
  refine (sum_le_sum (fun r _ => card_biUnion_le)).trans ?_
  rw [sum_comm]
  simpa using sum_le_sum (s := D) (fun f _ => twice f A)

variable {I : Type*} [Fintype I] {W : I → Type*} [∀ i, Fintype (W i)]

/-- The entire list of candidate vertices in any chart is short for every
retained radius. This also bounds the union over all charts. -/
theorem retain (D : ∀ i, Finset (W i → ℕ)) (s q : ℕ) (hq : 0 < q)
    (charts : Fintype.card I ≤ q) (size : ∀ i, Fintype.card (W i) ≤ q*s)
    (dict : ∀ i, (D i).card ≤ 2*q^4) :
    ∃ A ⊆ Icc (150*s) (300*s), 146*s ≤ A.card ∧
      ∀ r ∈ A, ∀ i, (candidates (D i) r).card ≤ q^6 := by
  classical
  let R := Icc (150*s) (300*s)
  let mass := fun r => ∑ i, (candidates (D i) r).card
  let B := R.filter fun r => q^6 < mass r
  have total : ∑ r ∈ B, mass r ≤ 4*s*q^6 := by
    unfold mass
    rw [sum_comm]
    have step (i : I) (_ : i ∈ univ) : ∑ r ∈ B, (candidates (D i) r).card ≤
        2*q^4 * (2*(q*s)) :=
      (candidates_sum _ _).trans (Nat.mul_le_mul (dict i) (Nat.mul_le_mul_left 2 (size i)))
    refine (sum_le_sum step).trans ?_
    rw [sum_const,smul_eq_mul,card_univ]
    refine (Nat.mul_le_mul_right _ charts).trans ?_
    rw [show (4:ℕ) = 2*2 by rfl]
    simp [pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have small : B.card ≤ 4*s := by
    have h := (sum_le_sum (s := B) (fun r hr => le_of_lt (mem_filter.mp hr).2)).trans total
    rw [sum_const,smul_eq_mul] at h
    exact Nat.le_of_mul_le_mul_right h (Nat.pow_pos hq)
  refine ⟨R \ B,sdiff_subset,?_,?_⟩
  · have h : R.card ≤ (R \ B).card + B.card := card_le_card_sdiff_add_card
    have e : R.card = 300*s+1-150*s := Nat.card_Icc _ _
    omega
  · intro r hr i
    have h := mem_sdiff.mp hr
    have le : mass r ≤ q^6 := le_of_not_gt (fun lt => h.2 (mem_filter.mpr ⟨h.1,lt⟩))
    exact (single_le_sum (f := fun j => (candidates (D j) r).card)
      (fun _ _ => Nat.zero_le _) (mem_univ i)).trans le

/-- For any up to q selected radii, one chart has at most q^7 possible
positions adjacent to one of the corresponding median boundaries. -/
theorem positions (D : Finset (V → ℕ)) (B : Finset ℕ) (q : ℕ)
    (size : B.card ≤ q) (good : ∀ r ∈ B, (candidates D r).card ≤ q^6) :
    ∃ P : Finset V, P.card ≤ q^7 ∧
      ∀ r ∈ B, ∀ f ∈ D, ∀ x, f x = r ∨ f x = r+1 → x ∈ P := by
  classical
  refine ⟨B.biUnion (candidates D),?_,?_⟩
  · refine card_biUnion_le.trans ((sum_le_sum good).trans ?_)
    rw [sum_const,smul_eq_mul,pow_succ q 6,Nat.mul_comm (q^6)]
    exact Nat.mul_le_mul_right _ size
  · intro r hr f hf x hx
    exact mem_biUnion.mpr ⟨r,hr,mem_candidates.mpr ⟨f,hf,hx⟩⟩

end RootedBallCounts
