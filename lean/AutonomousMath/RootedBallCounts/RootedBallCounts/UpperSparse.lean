import RootedBallCounts.UpperVisits

/-!
Uniform averaging for sparse centers and the exceptional vertices for which
no partial intersection with an earlier neighborhood was observed.
-/
namespace RootedBallCounts.Carving
open Finset
noncomputable section
open scoped Classical
variable {V : Type*} {h : ℕ}

def splitAtBall (B U : Set V) : Prop := (B ∩ U).Nonempty ∧ ¬ B ⊆ U

def toll (B U : Set V) : ℝ := if splitAtBall B U then 1 else 0

def near (B : Set V) (a : Schedule V h) : ℝ :=
  if ∃ j < h, (B ∩ a.hood j).Nonempty then 1 else 0

theorem toll_sum (B : Set V) (a : Schedule V h)
    (osc : ∀ y ∈ B, ∀ z ∈ B, a.d z ≤ a.d y + 2) :
    ∑ j ∈ range h, toll B (a.hood j) ≤ 2 * near B a := by
  unfold near
  split
  · let k := a.threshold B
    have one (i : ℕ) : (∑ j ∈ range h, if i = j then (1 : ℝ) else 0) ≤ 1 := by
      rw [sum_ite_eq]
      split <;> simp
    calc
      _ ≤ ∑ j ∈ range h, ((if k-1 = j then (1 : ℝ) else 0) +
          (if k-2 = j then (1 : ℝ) else 0)) := by
        apply sum_le_sum
        intro j hj
        unfold toll
        split
        · next hs =>
          have lt : j < k := Nat.lt_of_not_ge fun hl => hs.2 (a.contains (mem_range.mp hj) hl)
          have le : k-2 ≤ j := a.meets osc hs.1
          split <;> split <;> first | linarith | omega
        · split <;> split <;> linarith
      _ ≤ _ := by rw [sum_add_distrib]; linarith [one (k-1), one (k-2)]
  · next none =>
    rw [mul_zero]
    apply le_of_eq
    apply sum_eq_zero
    intro j hj
    exact ite_eq_right (fun hs : splitAtBall B (a.hood j) =>
      none ⟨j, mem_range.mp hj, hs.1⟩)

/-- Choose one radius for a sparse center by uniform averaging. -/
theorem sparse_index (B : V → Set V) (S : Finset V) (a : Schedule V h)
    (hpos : 0 < h) (osc : ∀ x ∈ S, ∀ y ∈ B x, ∀ z ∈ B x, a.d z ≤ a.d y + 2) :
    ∃ j < h, (h : ℝ) * ∑ x ∈ S, toll (B x) (a.hood j) ≤ 2 * ∑ x ∈ S, near (B x) a := by
  obtain ⟨j, hj, minj⟩ := exists_min_image (range h)
    (fun j => ∑ x ∈ S, toll (B x) (a.hood j)) (nonempty_range_iff.mpr hpos.ne')
  refine ⟨j, mem_range.mp hj, ?_⟩
  have bound := sum_le_sum minj
  rw [sum_const, nsmul_eq_mul, card_range, sum_comm] at bound
  rw [mul_sum _ _ (2 : ℝ)]
  exact bound.trans (sum_le_sum fun x hx => toll_sum _ a (osc x hx))

def bills (B : Set V) (us : List (Set V)) : ℝ := (us.map (toll B)).sum

def overlap (B : Set V) (as : List (Schedule V h)) : ℝ := (as.map (near B)).sum

theorem sparse (B : V → Set V) (S : Finset V) (as : List (Schedule V h))
    (hpos : 0 < h) (osc : ∀ a ∈ as, ∀ x ∈ S, ∀ y ∈ B x, ∀ z ∈ B x, a.d z ≤ a.d y + 2) :
    ∃ js : List ℕ, js.length = as.length ∧ (∀ j ∈ js, j < h) ∧
      (h : ℝ) * ∑ x ∈ S, bills (B x) (cuts as js) ≤ 2 * ∑ x ∈ S, overlap (B x) as := by
  induction as with
  | nil => exact ⟨[], by simp [cuts, bills, overlap]⟩
  | cons a as ih =>
    obtain ⟨j, hj, one⟩ := sparse_index B S a hpos (osc a (by simp))
    obtain ⟨js, len, legal, bound⟩ := ih fun t ht => osc t (List.mem_cons_of_mem _ ht)
    refine ⟨j :: js, by simp [len], ?_, ?_⟩
    · simpa using And.intro hj legal
    · simp only [cuts, bills, overlap, List.zipWith_cons_cons, List.map_cons,
        List.sum_cons, sum_add_distrib, mul_add]
      exact add_le_add one bound

theorem bills_nonneg (B : Set V) (us : List (Set V)) : 0 ≤ bills B us := by
  induction us with
  | nil => simp [bills]
  | cons u us ih =>
    change 0 ≤ toll B u + bills B us
    apply add_nonneg _ ih
    unfold toll
    split <;> simp

theorem visits_toll (B : Set V) (us : List (Set V)) (Y : Set V) (sub : Y ⊆ B) :
    visits Y us ≤ 1 + bills B us := by
  induction us generalizing Y with
  | nil => simp [visits, bills]
  | cons u us ih =>
    change visits Y (u :: us) ≤ 1 + (toll B u + bills B us)
    have recu := ih (Y \ u) (fun _ hy => sub hy.1)
    rw [visits, toll]
    by_cases meet : (Y ∩ u).Nonempty
    · rw [ite_eq_left meet]
      by_cases hfull : B ⊆ u
      · have eq : Y \ u = ∅ := Set.sdiff_eq_empty.mpr (Set.Subset.trans sub hfull)
        rw [eq, empty_visits]
        split <;> linarith [bills_nonneg B us]
      · obtain ⟨y, hy, hy'⟩ := meet
        rw [ite_eq_left (show splitAtBall B u from ⟨⟨y, sub hy, hy'⟩, hfull⟩)]
        linarith
    · rw [ite_eq_right meet]
      split <;> linarith

theorem exceptional (B : Set V) (us vs : List (Set V))
    (none : ¬ ∃ u ∈ us, splitAtBall B u) :
    visits B (us ++ vs) ≤ 1 + bills B vs := by
  have hz : bills B us = 0 := by
    induction us with
    | nil => simp [bills]
    | cons u us ih =>
      change toll B u + bills B us = 0
      have h : ¬ splitAtBall B u := fun hu => none ⟨u, by simp, hu⟩
      rw [toll, ite_eq_right h, zero_add]
      exact ih fun ⟨v, hv, hsplit⟩ => none ⟨v, List.mem_cons_of_mem _ hv, hsplit⟩
  have eq : bills B (us ++ vs) = bills B us + bills B vs := by simp [bills]
  have bound := visits_toll B (us ++ vs) B (Set.Subset.refl B)
  rwa [eq, hz, zero_add] at bound

end
end RootedBallCounts.Carving
