import RootedBallCounts.UpperBudget

/-!
A finite version of the counting argument after the geometric construction.
A single full chart may be sent in lieu of chart and link data.
-/
namespace RootedBallCounts.Encoding
open Finset Carving
noncomputable section
open scoped Classical
variable {D H A B V X : Type*} {C : H → Type*} {k m h g : ℕ}
variable [Fintype X] [Fintype V] [Fintype D] [Fintype H] [Fintype A] [Fintype B]
variable (R : Readers C ℕ A B)

omit [Fintype V] in
theorem count_with_full_chart (full : D → Option X) (E : X → V → V → Prop)
    (symm : ∀ i {x y}, E i x y → E i y x)
    (conn : ∀ i x y, Relation.ReflTransGen (E i) x y)
    (distinct : ∀ i j, (∃ w : V ≃ V, ∀ x y, E i x y ↔ E j (w x) (w y)) → i = j)
    (budget : ∀ i, (∃ d, full d = some i) ∨ affordable R k m (E i)) :
    Fintype.card X ≤ Fintype.card D + Fintype.card H *
      ((Fintype.card A + 1)^k * (Fintype.card B + 1)^m) := by
  let p := fun i => ∃ d, full d = some i
  let S := univ.filter p
  let T := univ.filter fun i => ¬p i
  have fs : ∀ i : S, ∃ d, full d = some i.val := fun i => (mem_filter.mp i.property).2
  choose f hf using fs
  have inj : Function.Injective f := by
    intro a b he
    have ht := hf a
    rw [he, hf b] at ht
    exact Subtype.ext (Option.some.inj ht.symm)
  have small : S.card ≤ Fintype.card D := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inj
  have ft : ∀ i : T, affordable R k m (E i) := fun i =>
    (budget i).resolve_left (mem_filter.mp i.property).2
  have large := count R (fun i : T => E i) (fun i => symm i) (fun i => conn i)
    (fun i j iso => Subtype.ext (distinct i j iso)) ft
  rw [Fintype.card_coe] at large
  have size : S.card + T.card = Fintype.card X := card_filter_add_card_filter_not p
  rw [← size]
  exact Nat.add_le_add small large

omit [Fintype X] [Fintype D] [Fintype H] [Fintype A] [Fintype B] in
theorem degree_bound (N : V → Finset V) (us : List (Set V)) (Δ : ℕ)
    (self : ∀ x, x ∈ N x) (cov : ∀ y, ∃ U ∈ us, y ∈ U)
    (deg : ∀ x, (N x).card ≤ Δ + 1) :
    (∑ x, incidences (↑(N x)) us) ≤ (Fintype.card V : ℝ) * Δ := by
  have each (x : V) : incidences (↑(N x)) us ≤ (Δ : ℝ) := by
    rw [incidence_card _ _ _ (self x) (fun y _ => cov y)]
    apply Nat.cast_le.mpr
    unfold targets
    rw [card_erase_of_mem (mem_image_of_mem _ (self x))]
    have le := card_image_le (s := N x) (f := owner us)
    have := deg x
    omega
  simpa using sum_le_sum (s := univ) (fun x _ => each x)

/-- For each graph the two families of schedules may differ. The alphabets,
chart readers, and bounds are common. The geometric inputs are oscillation
on closed unit balls, sparse overlap, coverage, and readability of links. -/
theorem partition_count [∀ a, Fintype (C a)]
    (full : D → Option X) (E : X → V → V → Prop)
    (symm : ∀ i {x y}, E i x y → E i y x)
    (conn : ∀ i x y, Relation.ReflTransGen (E i) x y)
    (distinct : ∀ i j, (∃ w : V ≃ V, ∀ x y, E i x y ↔ E j (w x) (w y)) → i = j)
    (N : X → V → Finset V) (ball : ∀ i x y, y ∈ N i x ↔ x = y ∨ E i x y)
    (as : X → List (Schedule V h)) (bs : X → List (Schedule V g))
    (hpos : 0 < h) (gpos : 0 < g)
    (oscA : ∀ i, ∀ a ∈ as i, ∀ x, ∀ y ∈ N i x, ∀ z ∈ N i x, a.d z ≤ a.d y + 2)
    (oscB : ∀ i, ∀ b ∈ bs i, ∀ x, ∀ y ∈ N i x, ∀ z ∈ N i x, b.d z ≤ b.d y + 2)
    (L : ℝ) (packing : ∀ i x, overlap (↑(N i x)) (bs i) ≤ L)
    (r e : ℝ) (hr : 0 < r) (hr' : r < 1) (he0 : 0 ≤ e) (he : (1-r^h)*e = r^h)
    (Δ : ℕ) (deg : ∀ i x, (N i x).card ≤ Δ + 1)
    (limit : ∀ i, min ((1-r^2) * Fintype.card V * (1 + (as i).length * e) / r^2 +
        2 * (Fintype.card V * L) / g) ((Fintype.card V : ℝ) * Δ) ≤ (k : ℝ))
    (exception : 2 * (Fintype.card V * L) / g ≤ (m : ℝ))
    (charts : ∀ i (is js : List ℕ), is.length = (as i).length → js.length = (bs i).length →
      (∀ a ∈ is, a < h) → (∀ b ∈ js, b < g) →
      (∃ d, full d = some i) ∨
      ((∀ y, ∃ U ∈ cuts (as i) is ++ cuts (bs i) js, y ∈ U) ∧
       available R (N i) (cuts (as i) is) (cuts (bs i) js) (E i))) :
    Fintype.card X ≤ Fintype.card D + Fintype.card H *
      ((Fintype.card A + 1)^k * (Fintype.card B + 1)^m) := by
  apply count_with_full_chart R full E symm conn distinct
  intro i
  obtain ⟨is, js, lenA, lenB, legalA, legalB, total, extra⟩ :=
    partition_bound univ (fun x => ↑(N i x)) (as i) (bs i) hpos gpos
      (fun a ha x _ => oscA i a ha x) (fun b hb x _ => oscB i b hb x)
      L (fun x _ => packing i x) hr hr' e he0 he
  rcases charts i is js lenA lenB legalA legalB with hd | ⟨cover, good⟩
  · exact Or.inl hd
  · rw [card_univ] at total extra
    have cap := degree_bound (N i) _ Δ (fun x => (ball i x x).mpr (Or.inl rfl)) cover (deg i)
    exact Or.inr (pay R _ _ _ (ball i) cover good ((le_min total cap).trans (limit i))
      (extra.trans exception))

end
end RootedBallCounts.Encoding
