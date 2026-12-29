import ComponentCosts.Diagram
import ComponentCosts.Compile
import ComponentCosts.Clones
import ComponentCosts.Minrank
import ComponentCosts.Amplify

/-! The instance is independent of the field and block length. -/
namespace ComponentCosts

open Module Label

variable {ι K : Type} [Field K] [Finite ι]

abbrev Receiver (F : Circuit ι) := Clone (Witness (diagram F))

noncomputable def unknown (F : Circuit ι) : Receiver F → Set (Receiver F) :=
  cloneUnknown (requests (diagram F))

theorem codeLower {F : Circuit ι} {d r : ℕ} (h : BlockFit K (unknown F) d r) :
    3*d ≤ r := by
  obtain ⟨V,hv⟩ := blockFit_iff.mp h
  simpa using clone_min (R := requests (diagram F)) hv

theorem codeUpper {F : Circuit ι} {d e : ℕ}
    {m : ι → End K (Fin d → K)} (h : Solves F e m) :
    BlockFit K (unknown F) d (3*d+e) := by
  let E := Fin d → K
  let W := Fin (3*d+e) → K
  have hw : finrank K W = 3*d+e := by simp [W]
  have dim : finrank K (E × E × E) ≤ finrank K W := by
    rw [hw]
    simp only [E,finrank_prod,finrank_pi,Fintype.card_fin]
    omega
  obtain ⟨g,hg⟩ := finrank_le_iff_exists_linearMap.mp dim
  have p : Valid (diagram F) d e (place m) := by simpa using place_valid h
  obtain ⟨V,hv⟩ := (valid_iff (d := d) (e := e) (T := diagram F) hw).mp ⟨_,valid_map g hg p⟩
  exact blockFit_iff.mpr (liftFits (by rw [hw]; omega) hv)

theorem codeExact {F : Circuit ι} {d : ℕ} :
    BlockFit K (unknown F) d (3*d) ↔ ∃ m : ι → End K (Fin d → K), Solves F 0 m := by
  constructor
  · intro h
    obtain ⟨V,hv⟩ := blockFit_iff.mp h
    have hw : finrank K (Fin (3*d) → K) = 3*d := by simp
    obtain ⟨P,hp⟩ := (valid_iff (T := diagram F) (e := 0) hw).mpr
      (lowerFits (R := requests (diagram F)) hw hv)
    exact Label.decode (E := Fin d → K) (by simp) hw hp
  · rintro ⟨m,hm⟩
    exact codeUpper hm

/-- Over every field, membership at the lower endpoint decides a finite system
of equations at the same dimension. The upper endpoint is always feasible. -/
theorem transfer {α β : Type} [Finite α] [Finite β] (L R : β → Term α) :
    ∃ (I : Type) (_ : Finite I) (U : I → Set I), (∀ i, i ∉ U i) ∧
    ∀ (k : Type) [Field k] (d : ℕ) [NeZero d],
    (∀ r, BlockFit k U d r → 3*d ≤ r) ∧ BlockFit k U d (3*d+1) ∧
    (BlockFit k U d (3*d) ↔ ∃ v : α → End k (Fin d → k), Realizes L R 0 v) := by
  obtain ⟨a,b,ha,hb,L',R',hs⟩ := amplify L R
  obtain ⟨I,hI,F,hF⟩ := compile L' R'
  refine ⟨Receiver F,inferInstance,unknown F,cloneUnknown_irrefl _,?_⟩
  intro k _ d _
  obtain ⟨m,hm⟩ := (hF k (Fin d → k) 1).mpr (hs k d).1
  exact ⟨fun _ => codeLower,codeUpper hm, codeExact.trans
    ((hF k (Fin d → k) 0).trans (hs k d).2)⟩

end ComponentCosts
