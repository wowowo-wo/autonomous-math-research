import RootedBallCounts.UpperSparse

/-!
The two simultaneous incidence bounds. Geometric averages for the first
centers and uniform averages for the last centers suffice independently.
-/
namespace RootedBallCounts.Carving
open Finset
noncomputable section
open scoped Classical
variable {V : Type*} {h g : ℕ} {r : ℝ}

theorem Run.legal {S : Finset V} {ks js c} (run : Run h S ks js c) :
    js.length = ks.length ∧ ∀ j ∈ js, j < h := by
  induction run with
  | nil => simp
  | cons hj _ ih => simpa [ih.1, hj] using ih.2

theorem bill_nonneg (x : V) (ks : List (V → ℕ)) (js : List ℕ) :
    0 ≤ bill x ks js := by
  induction ks generalizing js with
  | nil => simp [bill]
  | cons k ks ih =>
    cases js with
    | nil => simp [bill]
    | cons j js =>
      rw [bill]
      apply add_nonneg
      · by_cases h : k x ≤ j
        · have le : k x - 2 ≤ j := by omega
          simp [charge, hit, le, h]
        · simp only [charge, hit, ite_eq_right h, sub_zero]
          split <;> simp
      · split
        · exact ih js
        · exact le_rfl

def incidences (B : Set V) (us : List (Set V)) : ℝ := max 0 (visits B us - 1)

def longIncidences (B : Set V) (us vs : List (Set V)) : ℝ :=
  if ∃ u ∈ us, splitAtBall B u then 0 else incidences B (us ++ vs)

/-- Bounds for all incidences and those lacking a short description.
Here r is the geometric ratio, e the normalized tail, and L the upper
bound on the overlap of the largest sparse neighborhoods at each ball. -/
theorem partition_bound (S : Finset V) (B : V → Set V)
    (as : List (Schedule V h)) (bs : List (Schedule V g))
    (hpos : 0 < h) (gpos : 0 < g)
    (oscA : ∀ a ∈ as, ∀ x ∈ S, ∀ y ∈ B x, ∀ z ∈ B x, a.d z ≤ a.d y + 2)
    (oscB : ∀ b ∈ bs, ∀ x ∈ S, ∀ y ∈ B x, ∀ z ∈ B x, b.d z ≤ b.d y + 2)
    (L : ℝ) (packing : ∀ x ∈ S, overlap (B x) bs ≤ L)
    (hr : 0 < r) (hr' : r < 1) (e : ℝ) (he0 : 0 ≤ e) (he : (1-r^h)*e = r^h) :
    ∃ is js : List ℕ, is.length = as.length ∧ js.length = bs.length ∧
      (∀ i ∈ is, i < h) ∧ (∀ j ∈ js, j < g) ∧
      (∑ x ∈ S, incidences (B x) (cuts as is ++ cuts bs js)) ≤
         (1-r^2) * S.card * (1 + as.length * e) / r^2 + 2 * (S.card * L) / g ∧
      (∑ x ∈ S, longIncidences (B x) (cuts as is) (cuts bs js)) ≤
         2 * (S.card * L) / g := by
  have capped : ∀ k ∈ levels B as, ∀ x, k x ≤ h := by
    intro k hk
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hk
    exact fun x => a.threshold_le (B x)
  obtain ⟨is, c, run, bound⟩ := carving S (levels B as) hpos capped hr hr' e he0 he
  obtain ⟨len, legal⟩ := run.legal
  simp only [levels, List.length_map] at len bound
  obtain ⟨js, len', legal', bound'⟩ := sparse B S bs gpos oscB
  have small : (∑ x ∈ S, bills (B x) (cuts bs js)) ≤ 2 * (S.card * L) / g := by
    apply (le_div_iff₀ (Nat.cast_pos.mpr gpos)).mpr
    rw [mul_comm]
    apply bound'.trans
    have hsum := sum_le_sum packing
    rw [sum_const, nsmul_eq_mul] at hsum
    exact mul_le_mul_of_nonneg_left hsum (by norm_num)
  refine ⟨is, js, len, len', legal, legal', ?_, ?_⟩
  · have big : (∑ x ∈ S, bill x (levels B as) is) ≤
        (1-r^2) * S.card * (1 + as.length * e) / r^2 := by
      rw [run.total, le_div_iff₀ (pow_pos hr _), mul_comm]
      exact bound
    apply le_trans _ (add_le_add big small)
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro x hx
    have b := visit_bound B as x (fun a ha => oscA a ha x hx) is legal
      (B x) (Set.Subset.refl _) (cuts bs js) _ (visits_toll _ _) (bills_nonneg _ _)
    exact max_le (add_nonneg (bill_nonneg _ _ _) (bills_nonneg _ _)) (by linarith)
  · apply le_trans _ small
    apply sum_le_sum
    intro x _
    unfold longIncidences
    split
    · exact bills_nonneg _ _
    · next hn =>
      exact max_le (bills_nonneg _ _) (by linarith [exceptional _ _ (cuts bs js) hn])

end
end RootedBallCounts.Carving
