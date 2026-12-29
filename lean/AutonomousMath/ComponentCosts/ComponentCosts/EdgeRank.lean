import ComponentCosts.Vertex

/-! Edge differences have rank equal to the number of vertices minus
the number of components, multiplied by the dimension of a block. -/

namespace ComponentCosts.ExactCost

open Gadget Module
open scoped Classical

variable {X : Type} [DecidableEq X] [Fintype X]

def space (K : Type) [Field K] (d : ℕ) (S : Set (X × X)) :
    Submodule K (X → Fin d → K) :=
  Submodule.span K {v | ∃ e ∈ S, ∃ w : Fin d → K, v = delta e.1 e.2 w}

omit [Fintype X] in
theorem space_le_iff (K : Type) [Field K] (d : ℕ) (S : Set (X × X))
    (P : Submodule K (X → Fin d → K)) :
    space K d S ≤ P ↔ ∀ e ∈ S, ∀ w : Fin d → K, delta e.1 e.2 w ∈ P := by
  rw [space, Submodule.span_le]
  constructor
  · exact fun h e he w => h ⟨e, he, w, rfl⟩
  · rintro h _ ⟨e, he, w, rfl⟩
    exact h e he w

private abbrev Classes (S : Set (X × X)) :=
  Quotient (Relation.EqvGen.setoid (fun x y => (x,y) ∈ S))

/-- Loops, isolated vertices and duplicate orientations are allowed. -/
noncomputable def edgeRank (S : Set (X × X)) : ℕ :=
  Fintype.card X - Nat.card (Classes S)

omit [Fintype X] in
private theorem along (K : Type) [Field K] (d : ℕ) (S : Set (X × X))
    {x y : X} (h : Relation.EqvGen (fun a b => (a,b) ∈ S) x y) (w : Fin d → K) :
    delta x y w ∈ space K d S := by
  induction h with
  | rel x y h => exact (space_le_iff K d S _).mp le_rfl (x,y) h w
  | refl x => simp [delta]
  | symm x y _ ih => simpa only [delta, neg_sub] using (space K d S).neg_mem ih
  | trans x y z _ _ a b =>
    simpa only [delta, sub_add_sub_cancel] using (space K d S).add_mem a b

theorem space_rank (K : Type) [Field K] (d : ℕ) (S : Set (X × X)) :
    finrank K (space K d S) = edgeRank S * d := by
  let := Fintype.ofFinite (Classes S)
  let cl : X → Classes S := Quotient.mk _
  -- Sum each component, and place its total at a chosen representative.
  let F : (X → Fin d → K) →ₗ[K] (Classes S → Fin d → K) :=
    LinearMap.lsum K (fun _ : X => Fin d → K) K
      (fun x => LinearMap.single K (fun _ : Classes S => Fin d → K) (cl x))
  let G : (Classes S → Fin d → K) →ₗ[K] (X → Fin d → K) :=
    LinearMap.lsum K (fun _ : Classes S => Fin d → K) K
      (fun a => LinearMap.single K (fun _ : X => Fin d → K) a.out)
  have hf (x : X) (w : Fin d → K) : F (Pi.single x w) = Pi.single (cl x) w :=
    LinearMap.lsum_piSingle _ _ _ _ _ _
  have hg (a : Classes S) (w : Fin d → K) : G (Pi.single a w) = Pi.single a.out w :=
    LinearMap.lsum_piSingle _ _ _ _ _ _
  have surj : LinearMap.range F = ⊤ := by
    have h : F.comp G = LinearMap.id := by
      apply LinearMap.pi_ext
      intro a w
      rw [LinearMap.comp_apply, hg, hf, show cl a.out = a from a.out_eq]
      rfl
    exact LinearMap.range_eq_top.mpr fun v => ⟨G v, LinearMap.congr_fun h v⟩
  have ker : LinearMap.ker F = space K d S := by
    apply le_antisymm
    · let Q := (space K d S).mkQ
      have eq : Q.comp (G.comp F) = Q := by
        apply LinearMap.pi_ext
        intro x w
        rw [LinearMap.comp_apply, LinearMap.comp_apply, hf, hg]
        apply (Submodule.Quotient.eq _).mpr
        exact along K d S (Quotient.mk_out (s := Relation.EqvGen.setoid
          (fun a b => (a,b) ∈ S)) x) w
      intro v hv
      have h := LinearMap.congr_fun eq v
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mem_ker.mp hv,
        map_zero, map_zero] at h
      exact (Submodule.Quotient.mk_eq_zero _).mp h.symm
    · apply (space_le_iff K d S _).mpr
      rintro ⟨x,y⟩ hxy w
      have e : cl x = cl y := Quotient.sound (Relation.EqvGen.rel x y hxy)
      apply LinearMap.mem_ker.mpr
      change F ((Pi.single x w : X → Fin d → K) - Pi.single y w) = 0
      rw [map_sub, hf, hf, e, sub_self]
  have rank := F.finrank_range_add_finrank_ker
  have dim (I : Type) [Fintype I] : finrank K (I → Fin d → K) = Fintype.card I * d := by
    rw [finrank_pi_fintype]
    simp
  rw [ker, surj, finrank_top, dim (Classes S), dim X] at rank
  rw [edgeRank, Nat.card_eq_fintype_card, Nat.sub_mul]
  omega

end ComponentCosts.ExactCost
