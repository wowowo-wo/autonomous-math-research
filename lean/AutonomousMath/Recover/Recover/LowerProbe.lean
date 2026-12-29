import Recover.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Query lower bounds by coupling neighboring inputs

The input is indexed by a vector of symbols. Each distance query is public or
can be answered by testing a single proposed symbol at a single coordinate.
For each pair of vectors differing at just one coordinate we use the same
random tape. When both estimates are accurate, a common query separates the
vectors. We charge this pair of inputs to the run in which that test fails.
-/

namespace Recover
open Finset
open scoped Classical
noncomputable section

variable {X : Type} {C I Ω : Type*}

/-- Changing just one coordinate changes some entry by at least one. -/
def UnitGap (D : (C → I) → Table X) : Prop :=
  ∀ (z u : C → I) (i : C), z i ≠ u i → (∀ j, j ≠ i → z j = u j) →
    ∃ x y, 1 ≤ |D z x y - D u x y|

/-- Each ordered pair is public or reads just one equality test. -/
def OneTest (D : (C → I) → Table X) : Prop :=
  ∀ x y, (∀ z u, D z x y = D u x y) ∨
    ∃ (i : C) (v : I), ∀ z u, (z i = v ↔ u i = v) → D z x y = D u x y

/-- A consistency property of adaptive runs on a common tape.
The first query with different answers witnesses the implication. -/
def ProbeConsistent (D : (C → I) → Table X)
    (A : Ω → (C → I) → Table X) (Q : Ω → (C → I) → Finset (X × X)) : Prop :=
  ∀ t z u, A t z ≠ A t u →
    ∃ p ∈ Q t z, p ∈ Q t u ∧ D z p.1 p.2 ≠ D u p.1 p.2

/-- Pointwise accuracy, with no metric constraint on the estimate. -/
def Accurate (ε : ℝ) (a d : Table X) : Prop := ∀ x y, |a x y - d x y| < ε

/-- Mass of an event on a finite space of random tapes. -/
def tapeMass [Fintype Ω] (w : Ω → ℝ) (P : Ω → Prop) : ℝ :=
  ∑ t, w t * (if P t then 1 else 0)

/-- Every input has success probability at least two thirds. -/
def Reliable [Fintype Ω] (w : Ω → ℝ) (ε : ℝ)
    (A : Ω → (C → I) → Table X) (D : (C → I) → Table X) : Prop :=
  ∀ z, (2 : ℝ) / 3 ≤ tapeMass w (fun t => Accurate ε (A t z) (D z))

namespace Probe

private theorem different {a b d e : Table X}
    (h : ∃ x y, 1 ≤ |d x y - e x y|) (ha : Accurate (1/2) a d)
    (hb : Accurate (1/2) b e) : a ≠ b := by
  rintro rfl
  obtain ⟨x, y, hxy⟩ := h
  have hl := ha x y
  rw [abs_sub_comm] at hl
  linarith [abs_sub_le (d x y) (a x y) (e x y), hb x y]

private theorem tags [Nonempty C] [Nonempty I] {D : (C → I) → Table X}
    (h : OneTest D) :
    ∃ f : X × X → C × I, ∀ p z u,
      (z (f p).1 = (f p).2 ↔ u (f p).1 = (f p).2) → D z p.1 p.2 = D u p.1 p.2 := by
  have ht (p : X × X) : ∃ q : C × I, ∀ (z u : C → I),
      (z q.1 = q.2 ↔ u q.1 = q.2) → D z p.1 p.2 = D u p.1 p.2 := by
    rcases h p.1 p.2 with hp | ⟨i, v, hp⟩
    · exact ⟨Classical.ofNonempty, fun z u _ => hp z u⟩
    · exact ⟨(i,v), hp⟩
  exact ⟨fun p => (ht p).choose, fun p => (ht p).choose_spec⟩

variable [Fintype Ω] {w : Ω → ℝ}

private theorem couple {P R U V : Ω → Prop}
    (hw : ∀ t, 0 ≤ w t) (hw1 : ∑ t, w t = 1)
    (hP : 2/3 ≤ tapeMass w P) (hR : 2/3 ≤ tapeMass w R)
    (h : ∀ t, P t → R t → U t ∨ V t) :
    1/3 ≤ tapeMass w U + tapeMass w V := by
  have hsum : tapeMass w P + tapeMass w R ≤
      (∑ t, w t) + (tapeMass w U + tapeMass w V) := by
    unfold tapeMass
    simp only [← sum_add_distrib]
    refine sum_le_sum fun t _ => ?_
    have ht := hw t
    by_cases p : P t
    · by_cases r : R t
      · rcases h t p r with u | v
        · simp [p, r, u]
          split <;> linarith
        · simp [p, r, v]
          split <;> linarith
      · simp [p, r]
        split_ifs <;> linarith
    · simp [p]
      split_ifs <;> linarith
  linarith

/-- A charge for each different alternative, and zero for the original value. -/
private def cost (z : C → I) (q : C × I) : ℝ :=
  1/3 - if z q.1 = q.2 then 1/3 else 0

/-- Probability that this run queried a pair carrying a given tag. -/
private def hit (w : Ω → ℝ) (Q : Ω → (C → I) → Finset (X × X))
    (f : X × X → C × I) (z : C → I) (q : C × I) : ℝ :=
  tapeMass w fun t => q ∈ (Q t z).image f

variable {D : (C → I) → Table X} {A : Ω → (C → I) → Table X}
  {Q : Ω → (C → I) → Finset (X × X)}

private theorem hit_nonneg (hw : ∀ t, 0 ≤ w t) (f : X × X → C × I)
    (z : C → I) (q : C × I) : 0 ≤ hit w Q f z q := by
  simp only [hit, tapeMass]
  refine sum_nonneg fun t _ => mul_nonneg (hw t) ?_
  split <;> simp

private theorem edge (hgap : UnitGap D) (hc : ProbeConsistent D A Q)
    (hw : ∀ t, 0 ≤ w t) (hw1 : ∑ t, w t = 1)
    (ha : Reliable w (1/2) A D) (f : X × X → C × I)
    (hf : ∀ p (z u : C → I), (z (f p).1 = (f p).2 ↔ u (f p).1 = (f p).2) →
      D z p.1 p.2 = D u p.1 p.2)
    (z : C → I) (q : C × I) :
    cost z q ≤ hit w Q f z q +
      hit w Q f (Function.update z q.1 q.2) (q.1, z q.1) := by
  obtain ⟨i,v⟩ := q
  by_cases e : z i = v
  · simp only [cost, ite_eq_left e, sub_self]
    exact add_nonneg (hit_nonneg hw _ _ _) (hit_nonneg hw _ _ _)
  simp only [cost, ite_eq_right e, sub_zero]
  let u := Function.update z i v
  have ui : u i = v := Function.update_self _ _ _
  have uj : ∀ j, j ≠ i → z j = u j :=
    fun _ h => (Function.update_of_ne h v z).symm
  have gap := hgap z u i (ui.symm ▸ e) uj
  refine couple hw hw1 (ha z) (ha u) ?_
  intro t hz hu
  obtain ⟨p, hpz, hpu, hp⟩ := hc t z u (different gap hz hu)
  have hi : (f p).1 = i := by
    by_contra hn
    exact hp (hf p z u (by rw [uj _ hn]))
  by_cases hv : (f p).2 = v
  · exact Or.inl (mem_image.mpr ⟨p, hpz, Prod.ext hi hv⟩)
  have hv' : (f p).2 = z i := by
    by_contra hn
    exact hp (hf p z u (by rw [hi, ui]; simp [Ne.symm hn, Ne.symm hv]))
  exact Or.inr (mem_image.mpr ⟨p, hpu, Prod.ext hi hv'⟩)

variable [Fintype C] [Fintype I]

private theorem sum_cost (z : C → I) :
    ∑ q, cost z q = (Fintype.card C : ℝ) * (Fintype.card I - 1 : ℝ) / 3 := by
  rw [Fintype.sum_prod_type]
  simp [cost, sum_sub_distrib, nsmul_eq_mul]
  ring

private theorem sum_hits (hw : ∀ t, 0 ≤ w t) (f : X × X → C × I) (z : C → I) :
    ∑ q, hit w Q f z q ≤ ∑ t, w t * ((Q t z).card : ℝ) := by
  simp only [hit, tapeMass]
  rw [sum_comm]
  refine sum_le_sum fun t _ => ?_
  let S := (Q t z).image f
  have eq := @sum_boole (C × I) ℝ _ (fun q => q ∈ S)
    (fun _ => Classical.propDecidable _) univ
  rw [← mul_sum, eq]
  apply mul_le_mul_of_nonneg_left _ (hw t)
  apply Nat.cast_le.mpr
  refine le_trans (card_le_card ?_) (card_image_le (s := Q t z) (f := f))
  intro q hq
  simp only [mem_filter] at hq
  exact hq.2

/-- Reversing the replacement is an involution on oriented input pairs. -/
private def flipEdge (a : (C → I) × C × I) : (C → I) × C × I :=
  (Function.update a.1 a.2.1 a.2.2, a.2.1, a.1 a.2.1)

omit [Fintype C] [Fintype I] in
private theorem flip_involution : Function.Involutive (flipEdge (C := C) (I := I)) := by
  rintro ⟨z,i,v⟩
  simp [flipEdge]

private theorem sum_flip (F : (C → I) → C × I → ℝ) :
    (∑ z : C → I, ∑ q : C × I, F (Function.update z q.1 q.2) (q.1, z q.1)) =
    ∑ z, ∑ q, F z q := by
  have h := Equiv.sum_comp (Function.Involutive.toPerm _ flip_involution)
    (fun a : (C → I) × C × I => F a.1 a.2)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type (f := fun a => F a.1 a.2)] at h
  exact h

/-- Uniform double counting on secret vectors, without a worst-case choice. -/
private theorem averaged [Nonempty C] [Nonempty I]
    (hgap : UnitGap D) (ht : OneTest D) (hc : ProbeConsistent D A Q)
    (hw : ∀ t, 0 ≤ w t) (hw1 : ∑ t, w t = 1)
    (ha : Reliable w (1/2) A D) :
    (∑ _z : C → I, (Fintype.card C : ℝ) * (Fintype.card I - 1 : ℝ) / 6) ≤
    ∑ z, ∑ t, w t * ((Q t z).card : ℝ) := by
  obtain ⟨f, hf⟩ := tags ht
  have hp := edge hgap hc hw hw1 ha f hf
  have hsum := sum_le_sum (s := univ) fun z _ =>
    sum_le_sum (s := univ) fun q _ => hp z q
  simp only [sum_cost, sum_add_distrib] at hsum
  rw [sum_flip (hit w Q f)] at hsum
  have hcost := sum_le_sum (s := univ) fun z _ => sum_hits (Q := Q) hw f z
  simp only [sum_const, nsmul_eq_mul] at hsum ⊢
  linarith

end Probe

/-- A successful randomized strategy has expected trace size at least
the number of coordinate alternatives divided by six on some input.
Queries may repeat, and the bound counts each distinct ordered pair only once. -/
theorem probe_lower [Fintype C] [Fintype I] [Nonempty I] [Fintype Ω]
    (D : (C → I) → Table X) (hgap : UnitGap D) (ht : OneTest D)
    (w : Ω → ℝ) (hw : ∀ t, 0 ≤ w t) (hw1 : ∑ t, w t = 1)
    (A : Ω → (C → I) → Table X) (Q : Ω → (C → I) → Finset (X × X))
    (hc : ProbeConsistent D A Q) (ha : Reliable w (1/2) A D) :
    ∃ z, (Fintype.card C : ℝ) * (Fintype.card I - 1 : ℝ) / 6 ≤
      ∑ t, w t * ((Q t z).card : ℝ) := by
  cases isEmpty_or_nonempty C with
  | inl h =>
    refine ⟨Classical.ofNonempty, ?_⟩
    rw [Fintype.card_eq_zero_iff.mpr h, Nat.cast_zero, zero_mul, zero_div]
    exact sum_nonneg fun t _ => mul_nonneg (hw t) (Nat.cast_nonneg _)
  | inr h =>
    have he := Probe.averaged hgap ht hc hw hw1 ha
    by_contra! hn
    exact he.not_gt (sum_lt_sum_of_nonempty univ_nonempty fun z _ => hn z)

end
end Recover
