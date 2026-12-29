import Multicoloring.KneserRigidity
import Multicoloring.Minrank

namespace Multicoloring.Kneser.Design

open Module

variable {Ω ι : Type} [DecidableEq Ω] {r : ℕ}
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {d : ℕ}

private theorem saturated (C : Finset ι) (p : ι → Module.End K V)
    (dim : finrank K V = C.card * d) (rank : ∀ i, finrank K (LinearMap.range (p i)) = d)
    (idem : ∀ i, p i * p i = p i)
    (kill : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → p i * p j = 0) :
    ∀ x, ∑ i ∈ C, p i x = x := by
  classical
  let L := LinearMap.lsum K (fun i : C => ↥(LinearMap.range (p i))) K
    (fun i => (LinearMap.range (p i)).subtype)
  have read (t : ∀ i : C, LinearMap.range (p i)) (i : C) : p i (L t) = (t i).val := by
    simp only [L, LinearMap.lsum_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, Submodule.subtype_apply]
    rw [map_sum, Finset.sum_eq_single i]
    · obtain ⟨a,ha⟩ := (t i).property
      rw [← ha]
      exact LinearMap.congr_fun (idem i) a
    · intro j _ hj
      obtain ⟨a,ha⟩ := (t j).property
      rw [← ha]
      exact LinearMap.congr_fun (kill i i.property j j.property
        (fun eq => hj (Subtype.ext eq.symm))) a
    · simp
  have inj : Function.Injective L := by
    intro t s h
    funext i
    exact Subtype.ext (by rw [← read t i, h, read])
  have full : LinearMap.range L = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj inj, finrank_pi_fintype, dim]
    simp [rank]
  intro x
  obtain ⟨t,rfl⟩ := LinearMap.range_eq_top.mp full x
  rw [← Finset.sum_coe_sort]
  simp only [read]
  simp only [L, LinearMap.lsum_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, Submodule.subtype_apply]

/-- In a saturated design, all block ranks are sums of nonnegative label weights. -/
theorem rank_weights [Finite ι] (g : Design Ω ι r)
    (fit : BlockFit K (fun i => {j | Disjoint (g.labels i) (g.labels j)}) d (r * d)) :
    ∃ w : Ω → ℕ, ∀ t, ∑ a ∈ g.labels t, w a = d := by
  obtain ⟨W,hW⟩ := blockFit_iff.mp fit
  obtain ⟨p,hp,idem,kill⟩ := Magic.projections hW
  have ranks (i) : finrank K (LinearMap.range (p i)) = d := by rw [hp]; exact hW.1 i
  let D : Resolution g K (Fin (r*d) → K) :=
    { p := p
      idem := fun i x => LinearMap.congr_fun (idem i) x
      kill := fun i j h x => LinearMap.congr_fun (kill i j h) x
      total := fun C hC hm => saturated C p (by simp [hC]) ranks idem
        (fun i hi j hj h => kill i j (hm hi hj h)) }
  refine ⟨fun a => finrank K (D.atom a), fun t => ?_⟩
  rw [← D.atom_rank, ← D.decompose]
  exact ranks t

end Multicoloring.Kneser.Design
