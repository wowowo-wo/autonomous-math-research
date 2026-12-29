import Hierarchy.Rows

/-!
# Maximum stable mass under a component weight bound

A feasible residual set has light components. For every test deletion, the lost
mass is at most its charge at the ambient weight. The empty set is feasible
even at a negative threshold. For separated regions the union of feasible sets
is feasible, and its mass is the sum of the two masses.
-/

namespace Hierarchy

open Finset

variable {V : Type*} [DecidableEq V]
variable {G : SimpleGraph V} {L : V → Finset V} {w c : V → ℝ}
  {A B N W : Finset V} {t u v : ℝ}

private theorem empty_admissible (G : SimpleGraph V) (L : V → Finset V)
    (w c : V → ℝ) (N : Finset V) (t : ℝ) :
    Light G w ∅ t ∧ Stable G L w c N ∅ := by
  constructor
  · intro U hU
    obtain ⟨x, hx⟩ := hU.ne
    exact (notMem_empty x (hU.sub hx)).elim
  · intro S hS _
    have he : S = ∅ := Subset.antisymm hS (empty_subset _)
    simp [he, price]

private theorem best_witness (G : SimpleGraph V) (L : V → Finset V)
    (w c : V → ℝ) (N : Finset V) (t : ℝ) :
    ∃ W ⊆ N, Light G w W t ∧ Stable G L w c N W ∧
      ∀ X ⊆ N, Light G w X t → Stable G L w c N X → mass G L w c X ≤ mass G L w c W := by
  classical
  let feasible := N.powerset.filter fun X => Light G w X t ∧ Stable G L w c N X
  have mem (X : Finset V) : X ∈ feasible ↔ X ⊆ N ∧ Light G w X t ∧ Stable G L w c N X := by
    simp [feasible]
  have hne : feasible.Nonempty :=
    ⟨∅, (mem ∅).mpr ⟨empty_subset _, empty_admissible G L w c N t⟩⟩
  obtain ⟨W, hW, hmax⟩ := exists_max_image feasible (mass G L w c) hne
  obtain ⟨hs, hl, hp⟩ := (mem W).mp hW
  exact ⟨W, hs, hl, hp, fun X hX hx hy => hmax X ((mem X).mpr ⟨hX, hx, hy⟩)⟩

/-- Maximum retained mass of a stable subset of `N` whose components all
have weight at most `t`. -/
noncomputable def best (G : SimpleGraph V) (L : V → Finset V)
    (w c : V → ℝ) (N : Finset V) (t : ℝ) : ℝ :=
  mass G L w c (Classical.choose (best_witness G L w c N t))

theorem best_attained (G : SimpleGraph V) (L : V → Finset V)
    (w c : V → ℝ) (N : Finset V) (t : ℝ) :
    ∃ W ⊆ N, Light G w W t ∧ Stable G L w c N W ∧ best G L w c N t = mass G L w c W := by
  obtain ⟨hs, hl, hp, _⟩ := Classical.choose_spec (best_witness G L w c N t)
  exact ⟨_, hs, hl, hp, rfl⟩

theorem best_ge (hW : W ⊆ N) (hl : Light G w W t) (hs : Stable G L w c N W) :
    mass G L w c W ≤ best G L w c N t :=
  (Classical.choose_spec (best_witness G L w c N t)).2.2.2 W hW hl hs

theorem best_nn (G : SimpleGraph V) (L : V → Finset V)
    (w c : V → ℝ) (N : Finset V) (t : ℝ) : 0 ≤ best G L w c N t := by
  obtain ⟨hl, hs⟩ := empty_admissible G L w c N t
  simpa [mass] using best_ge (empty_subset N) hl hs

theorem best_le (G : SimpleGraph V) (L : V → Finset V) (w c : V → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hc : ∀ x, 0 ≤ c x) (N : Finset V) (t : ℝ) :
    best G L w c N t ≤ mass G L w c N := by
  obtain ⟨W, hW, _, _, he⟩ := best_attained G L w c N t
  exact he.le.trans (mass_mono G L w c hw hc hW)

/-- Increasing the ambient weight only increases the charge available for
each deletion. -/
theorem Stable.enlarge (hs : Stable G L w c A W)
    (hw : ∀ x, 0 ≤ w x) (hc : ∀ x, 0 ≤ c x) (hA : A ⊆ N) :
    Stable G L w c N W := by
  intro S hS ht
  exact (hs S hS ht).trans (mul_le_mul_of_nonneg_right (price_mono hw hA) (price_nn hc S))

theorem best_mono (G : SimpleGraph V) (L : V → Finset V) (w c : V → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hc : ∀ x, 0 ≤ c x) (hA : A ⊆ N) (hut : u ≤ t) :
    best G L w c A u ≤ best G L w c N t := by
  obtain ⟨W, hW, hl, hs, he⟩ := best_attained G L w c A u
  exact he.le.trans (best_ge (hW.trans hA) (fun U hU => (hl U hU).trans hut)
    (hs.enlarge hw hc hA))

theorem best_full (hw : ∀ x, 0 ≤ w x) (hc : ∀ x, 0 ≤ c x)
    (hs : Stable G L w c N N) :
    best G L w c N (price w N) = mass G L w c N := by
  exact le_antisymm (best_le G L w c hw hc _ _)
    (best_ge (Subset.refl _) (fun _ hU => price_mono hw hU.sub) hs)

private theorem closed_sides (hsep : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y) :
    ClosedIn G (A ∪ B) A ∧ ClosedIn G (A ∪ B) B := by
  constructor
  · intro x hx y hy e
    exact (mem_union.mp hy).resolve_right (fun h => hsep x hx y h e)
  · intro y hy x hx e
    exact (mem_union.mp hx).resolve_left (fun h => hsep x h y hy e.symm)

/-- The cells on either side are unchanged when two separated sets are joined. -/
theorem mass_add (G : SimpleGraph V) (L : V → Finset V) (w c : V → ℝ)
    (hd : Disjoint A B) (hsep : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y) :
    mass G L w c (A ∪ B) = mass G L w c A + mass G L w c B := by
  obtain ⟨ha, hb⟩ := closed_sides hsep
  unfold mass
  rw [sum_union hd]
  congr 1
  · exact sum_congr rfl fun x hx => by rw [kept, kept, cell_agree subset_union_left ha hx]
  · exact sum_congr rfl fun x hx => by rw [kept, kept, cell_agree subset_union_right hb hx]

/-- Every component of a separated union is a component of one side. -/
theorem Light.join (ha : Light G w A u) (hb : Light G w B v)
    (hsep : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y) (hu : u ≤ t) (hv : v ≤ t) :
    Light G w (A ∪ B) t := by
  obtain ⟨ca, cb⟩ := closed_sides hsep
  intro U hU
  obtain ⟨x, hx⟩ := hU.ne
  rw [← hU.cell_eq hx]
  rcases mem_union.mp (hU.sub hx) with h | h
  · rw [cell_agree subset_union_left ca h]
    exact (ha _ (cell_piece G h)).trans hu
  · rw [cell_agree subset_union_right cb h]
    exact (hb _ (cell_piece G h)).trans hv

/-- Split a deletion across the two sides. Both the mass lost and the charge
are additive, with the ambient weight fixed at that of `N`. -/
theorem Stable.join (ha : Stable G L w c N A) (hb : Stable G L w c N B)
    (hd : Disjoint A B) (hsep : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y) :
    Stable G L w c N (A ∪ B) := by
  intro S hS ht
  have part {T : Finset V} (h : T ⊆ A ∪ B) : Test G L T (S ∩ T) := by
    obtain ⟨z,hs,closed⟩ := ht
    exact ⟨z,inter_subset_left.trans hs,fun i hi j hj p =>
      mem_inter.mpr ⟨closed i (mem_inter.mp hi).1 j hj (p.mono h),p.right⟩⟩
  have hda : Disjoint (S ∩ A) (S ∩ B) := hd.mono inter_subset_right inter_subset_right
  have cost : price c S = price c (S ∩ A) + price c (S ∩ B) := by
    have he : (S ∩ A) ∪ (S ∩ B) = S := by
      rw [← inter_union_distrib_left, inter_eq_left.mpr hS]
    unfold price
    rw [← sum_union hda, he]
  have hd' : Disjoint (A \ S) (B \ S) := hd.mono sdiff_subset sdiff_subset
  have hsep' : ∀ x ∈ A \ S, ∀ y ∈ B \ S, ¬ G.Adj x y :=
    fun x hx y hy => hsep x (sdiff_subset hx) y (sdiff_subset hy)
  have ha' := ha (S ∩ A) inter_subset_right (part subset_union_left)
  have hb' := hb (S ∩ B) inter_subset_right (part subset_union_right)
  rw [sdiff_inter_self_right] at ha' hb'
  rw [mass_add G L w c hd hsep, union_sdiff_distrib, mass_add G L w c hd' hsep',
    cost, mul_add]
  linarith only [ha', hb']

/-- Combine optimal residual sets for disjoint regions with no edge between
them. The two thresholds may be smaller than the new threshold. -/
theorem best_split (G : SimpleGraph V) (L : V → Finset V) (w c : V → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hc : ∀ x, 0 ≤ c x)
    (hA : A ⊆ N) (hB : B ⊆ N) (hd : Disjoint A B)
    (hsep : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y)
    (t u v : ℝ) (hu : u ≤ t) (hv : v ≤ t) :
    best G L w c A u + best G L w c B v ≤ best G L w c N t := by
  obtain ⟨X, hx, lx, sx, ex⟩ := best_attained G L w c A u
  obtain ⟨Y, hy, ly, sy, ey⟩ := best_attained G L w c B v
  have hd' : Disjoint X Y := hd.mono hx hy
  have hsep' : ∀ x ∈ X, ∀ y ∈ Y, ¬ G.Adj x y :=
    fun x hx' y hy' => hsep x (hx hx') y (hy hy')
  rw [ex, ey, ← mass_add G L w c hd' hsep']
  exact best_ge (union_subset (hx.trans hA) (hy.trans hB)) (lx.join ly hsep' hu hv)
    ((sx.enlarge hw hc hA).join (sy.enlarge hw hc hB) hd' hsep')

end Hierarchy
