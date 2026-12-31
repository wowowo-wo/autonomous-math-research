import OrbitRadius.Data
import Mathlib.Data.Fintype.Lattice
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.Perm

namespace OrbitRadius
variable {B Q : Type}

theorem finiteBounds_exists (r : Mat B) (d : Mat Q) [Finite B] [Finite Q]
    [Nonempty Q] [Nontrivial B] : ∃ _c : Bounds r d, True := by
  classical
  let G := {g : Q ≃ Q // Iso d g}
  let _ : Nonempty G := ⟨⟨Equiv.refl Q, fun _ _ => rfl⟩⟩
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Finite G := Finite.of_injective (fun g : G => g.val) Subtype.val_injective
  let lo (x y : Q) := Finite.exists_min (fun g : G => d.d (g.val x) y)
  let hi (x y : Q) := Finite.exists_max (fun g : G => d.d (g.val x) y)
  let p (x y : Q) := d.d ((lo x y).choose.val x) y
  let q (x y : Q) := d.d ((hi x y).choose.val x) y
  obtain ⟨⟨g,z⟩,hm⟩ := Finite.exists_max (fun v : G × Q => d.d (v.1.val v.2) v.2)
  obtain ⟨⟨i,j⟩,ht⟩ := Finite.exists_max (fun v : B × B => r.d v.1 v.2)
  have ne : i ≠ j := by
    obtain ⟨a,b,hab⟩ := exists_pair_ne B
    intro e
    have h : r.d a b ≤ r.d i j := ht (a,b)
    rw [e,r.refl] at h
    exact (r.pos hab).not_ge h
  let T := r.d i j
  let w (x y : Q) := q x y + T - max 0 (p x y - T)
  obtain ⟨⟨x,y⟩,hw⟩ := Finite.exists_max (fun v : Q × Q => w v.1 v.2)
  refine ⟨{
    p := p
    q := q
    M := d.d (g.val z) z
    T := T
    A := w x y
    p_le := fun {f} hf a b => (lo a b).choose_spec ⟨f,hf⟩
    le_q := fun {f} hf a b => (hi a b).choose_spec ⟨f,hf⟩
    low := fun a b => ⟨_, (lo a b).choose.property, rfl⟩
    high := fun a b => ⟨_, (hi a b).choose.property, rfl⟩
    mov := fun {f} hf a => hm (⟨f,hf⟩,a)
    maxMov := ⟨_,g.property,z,rfl⟩
    rad := fun a b => ht (a,b)
    diam := ⟨i,j,ne,rfl⟩
    width := fun a b => sub_le_iff_le_add.mp (hw (a,b))
    maxWidth := ⟨x,y,(sub_add_cancel _ _).symm⟩
  }, trivial⟩
end OrbitRadius
