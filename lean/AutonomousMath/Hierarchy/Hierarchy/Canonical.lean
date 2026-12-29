import Hierarchy.Rows

/-!
# Canonical labels for a fixed order

Every route meets the common canonical labels of its endpoints. If ranks
are distinct, each entry of a canonical label is forced by the route that
witnesses its membership.
-/

namespace Hierarchy

open Finset

variable {V : Type*}

/-- Every route between two vertices meets a common entry of their labels. -/
def AllPaths [Fintype V] [DecidableEq V] (G : SimpleGraph V) (L : V → Finset V) : Prop :=
  ∀ x y, ¬ Route G (univ \ (L x ∩ L y)) x y

/-- Each stored vertex has at least the priority of the owner of the label. -/
def Hierarchical (r : V → ℕ) (L : V → Finset V) : Prop :=
  ∀ x, ∀ v ∈ L x, r v ≤ r x

variable {G : SimpleGraph V} {L : V → Finset V} {r : V → ℕ}

/-- The minimum rank in the connected piece containing both endpoints
witnesses a common canonical entry in any larger ambient set. -/
theorem Route.common_hub {U N : Finset V} {x y : V} (p : Route G U x y)
    (h : U ⊆ N) (r : V → ℕ) :
    ∃ v ∈ U, v ∈ hubs G N r x ∧ v ∈ hubs G N r y := by
  obtain ⟨C, hC, hx⟩ := exists_piece G p.left
  obtain ⟨v, hv, hmin⟩ := exists_min_image C r hC.ne
  have hsub : C ⊆ N.filter (fun z => r v ≤ r z) :=
    fun z hz => mem_filter.mpr ⟨h (hC.sub hz), hmin z hz⟩
  have hub (z) (hz : z ∈ C) : v ∈ hubs G N r z :=
    hubs_mem.mpr ⟨h (hC.sub hv), (hC.joined z hz v hv).mono hsub⟩
  exact ⟨v, hC.sub hv, hub x hx, hub y (hC.closed.follow hx p)⟩

theorem hubs_hierarchical (G : SimpleGraph V) (N : Finset V) (r : V → ℕ) :
    Hierarchical r (hubs G N r) :=
  fun _ _ hv => (mem_filter.mp (hubs_mem.mp hv).2.left).2

variable [Fintype V] [DecidableEq V]

/-- Trivial routes force every owner to appear in its own label. -/
theorem AllPaths.self_mem (h : AllPaths G L) (x : V) : x ∈ L x := by
  by_contra hx
  exact h x x (.start (mem_sdiff.mpr ⟨mem_univ x, fun h' => hx (mem_inter.mp h').1⟩))

/-- An all-paths labeling covers any induced graph and any set of weighted rows. -/
theorem AllPaths.covers (h : AllPaths G L) (w : V → ℝ) (N : Finset V) :
    Covers G L w N :=
  fun x _ _ y _ _ p => h x y (p.mono (sdiff_subset_sdiff (subset_univ _) (Subset.refl _)))

theorem hubs_allPaths (G : SimpleGraph V) (r : V → ℕ) : AllPaths G (hubs G univ r) := by
  intro x y p
  obtain ⟨v, hv, hx, hy⟩ := p.common_hub (subset_univ _) r
  exact (mem_sdiff.mp hv).2 (mem_inter.mpr ⟨hx, hy⟩)

/-- In a strict priority order, a witness for `v` uses only vertices of
rank at least `r v`. Of these vertices only `v` may occur in its own label. -/
theorem hubs_minimal (hr : Function.Injective r) (h : AllPaths G L)
    (hh : Hierarchical r L) (x : V) : hubs G univ r x ⊆ L x := by
  intro v hv
  by_contra hx
  apply h x v
  refine (hubs_mem.mp hv).2.mono ?_
  intro y hy
  obtain ⟨hyN, hle⟩ := mem_filter.mp hy
  refine mem_sdiff.mpr ⟨hyN, fun hxy => ?_⟩
  obtain ⟨hyx, hyv⟩ := mem_inter.mp hxy
  exact hx ((hr (le_antisymm (hh v y hyv) hle)) ▸ hyx)

end Hierarchy
