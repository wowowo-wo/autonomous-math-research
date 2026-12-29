import MergeRanks.Read

/-! The activation time of a retained pair is found by scanning a finite
list. The tests may change even after a pair first becomes eligible. -/
namespace MergeRanks
open Finset
variable {V : Type*} [DecidableEq V] [Fintype V] {G H : V → V → Prop}
  {S W C E T : Finset V} {f g : V → V} {x y z : V} {k u v : ℕ} {U : Finset ℕ}


variable {d : V → V → ℝ} {R : Finset V → ℕ → ℝ}

noncomputable def times (R : Finset V → ℕ → ℝ) (k : ℕ) (U : Finset ℕ) : Finset ℝ :=
  insert 0 (((univ.powersetCard k) ×ˢ U).image (fun p => R p.1 p.2))

noncomputable def eligible (R : Finset V → ℕ → ℝ) (k : ℕ) (U : Finset ℕ)
    (x y : V) : Finset ℝ := by
  classical
  exact (times R k U).filter (fun t => 0 ≤ t ∧ Accept (fun S u => R S u ≤ t) k U x y)

noncomputable def price (R : Finset V → ℕ → ℝ) (k : ℕ) (U : Finset ℕ) (x y : V) : ℝ :=
  if x = y then 0 else if h : (eligible R k U x y).Nonempty then
    (eligible R k U x y).min' h else 0

omit [DecidableEq V] in
theorem times_mem (hs : S.card = k) (hu : u ∈ U) : R S u ∈ times R k U :=
  mem_insert_of_mem (mem_image.mpr ⟨(S,u),mem_product.mpr
    ⟨mem_powersetCard.mpr ⟨subset_univ _,hs⟩,hu⟩,rfl⟩)

theorem eligible_iff (hd : IsMetric d) (hu : ∀ i ∈ U, 1 ≤ i ∧ i < k) (hi : k-1 ∈ U)
    (hr : ∀ S : Finset V, S.card = k → ∀ i ∈ U, R S i = mergeTime d S i)
    {t : ℝ} :
    t ∈ eligible R k U x y ↔ t ∈ times R k U ∧ 0 ≤ t ∧ Keep (threshold d t) k U x y := by
  classical
  unfold eligible
  rw [mem_filter]
  refine and_congr_right fun _ => and_congr_right fun ht =>
    accept_iff (hd.symm_threshold t) hu hi ?_
  intro S sk i ui
  obtain ⟨a,b⟩ := hu i ui
  rw [hr S sk i ui,mergeTime_le_iff hd a (by rwa [sk]) ht]

theorem first_time (hd : IsMetric d) (hu : ∀ i ∈ U, 1 ≤ i ∧ i < k)
    (hk : 3 ≤ k) (hi : k-1 ∈ U)
    (hr : ∀ S : Finset V, S.card = k → ∀ i ∈ U, R S i = mergeTime d S i)
    (ne : x ≠ y) :
    ∃ t ∈ eligible R k U x y, t ≤ d x y := by
  let F := (times R k U).filter (· ≤ d x y)
  have zero : 0 ∈ F := mem_filter.mpr ⟨mem_insert_self _ _,hd.nonneg x y⟩
  have pos : F.Nonempty := ⟨0,zero⟩
  let t := F.max' pos
  have mt : t ∈ F := max'_mem F pos
  have ht : 0 ≤ t := le_max' F _ zero
  obtain ⟨tm,tl⟩ := mem_filter.mp mt
  have e : Same (threshold d (d x y)) (threshold d t) k U := by
    intro S sk i ui
    obtain ⟨a,b⟩ := hu i ui
    rw [← mergeTime_le_iff hd a (by rwa [sk]) (hd.nonneg x y),
        ← mergeTime_le_iff hd a (by rwa [sk]) ht, ← hr S sk _ ui]
    exact ⟨fun p => le_max' F _ (mem_filter.mpr ⟨times_mem sk ui,p⟩),fun p => p.trans tl⟩
  have keep := keep_edge (hd.symm_threshold (d x y)) hk hu ne le_rfl
  exact ⟨t,(eligible_iff hd hu hi hr).mpr ⟨tm,ht,keep.transfer
    (hd.symm_threshold _) (hd.symm_threshold _) e hu hi⟩,tl⟩

theorem price_bounds (hd : IsMetric d) (hu : ∀ i ∈ U, 1 ≤ i ∧ i < k)
    (hk : 3 ≤ k) (he : Enough (Fintype.card V) k U)
    (hr : ∀ S : Finset V, S.card = k → ∀ i ∈ U, R S i = mergeTime d S i)
    (x y : V) : d x y ≤ 2 * price R k U x y ∧ price R k U x y ≤ d x y := by
  by_cases ne : x = y
  · subst y; simp [price,hd.refl]
  have hi := he.2.2.1
  obtain ⟨t,tm,tl⟩ := first_time hd hu hk hi hr ne
  have hn : (eligible R k U x y).Nonempty := ⟨t,tm⟩
  have e : price R k U x y = (eligible R k U x y).min' hn := by
    simp [price,ne,hn]
  rw [e]
  refine ⟨?_, ((eligible R k U x y).min'_le t tm).trans tl⟩
  obtain ⟨_,hp,h⟩ := (eligible_iff hd hu hi hr).mp (min'_mem _ hn)
  rcases h.two_step (hd.symm_threshold _) ne he hk hu with a|⟨z,b,c⟩
  · exact le_trans a (by linarith only [hp])
  rw [two_mul]
  exact (hd.triangle x z y).trans (add_le_add b c)

end MergeRanks
