import Recover.Geo

/-! # An intrinsic description of all certificates -/
namespace Recover
open Geo
variable {X : Type} [Fintype X] {d : Table X}

/-- A pair is dispensable exactly when a sum and a difference can
both be witnessed by third labels. These labels may be different. -/
def Redundant (d : Table X) (x y : X) : Prop :=
  (∃ z, z ≠ x ∧ z ≠ y ∧ d x y = d x z + d z y) ∧
  ∃ z, z ≠ x ∧ z ≠ y ∧ (d x z = d x y + d z y ∨ d z y = d x z + d x y)

theorem certificate_iff (md : Metric d) (F : Finset (X × X)) :
    Cert d F ↔ ∀ x y, x ≠ y → (x,y) ∉ F → (y,x) ∉ F → Redundant d x y := by
  let R (x y) := (x,y) ∈ F ∨ (y,x) ∈ F
  have sym : ∀ a b, R a b → R b a := fun _ _ h => h.symm
  constructor
  · intro c x y e q r
    have eq (a) (ma : Metric a) (h : Respects R d a) : a = d :=
      c a ma (fun z hz => h _ _ (.inl hz))
    have miss (z) (h : R x z) : z ≠ y := by
      rintro rfl
      exact h.elim q r
    obtain ⟨w,hw,hx,up⟩ := upper_neighbor md sym e (by
      intro a ma h
      rw [eq a ma h])
    obtain ⟨v,hv,vx,lo⟩ := lower_neighbor md sym e (by
      intro a ma h
      rw [eq a ma h])
    exact ⟨⟨w,hx,miss w hw,up⟩,v,vx,miss v hv,lo⟩
  intro h a ma ag
  have ha : Respects R d a := by
    rintro u v (l|r)
    · exact ag (u,v) l
    rw [ma.symm u v,md.symm u v]
    exact ag (v,u) r
  rcases first_failure R d with ok | ⟨x,y,bad⟩
  · funext x y
    exact le_antisymm ((ok x y).1 a ma ha) ((ok x y).2 a ma ha)
  exfalso
  have xy : x ≠ y := by
    rintro rfl
    rcases bad with u|l
    · exact u.fails fun e me _ => by rw [me.diag, md.diag]
    exact l.fails fun e me _ => by rw [me.diag,md.diag]
  obtain ⟨⟨z,hz,zy,p⟩,w,hw,wy,q⟩ :=
    h x y xy (fun t => bad.absent (.inl t)) (fun t => bad.absent (.inr t))
  rcases bad with u|l
  · apply u.fails
    intro e me g
    have m := u.prior x z (by linarith [md.pos zy]) e me g
    have n := u.prior z y (by linarith [md.pos hz.symm]) e me g
    exact (me.tri x z y).trans (p ▸ add_le_add m n)
  apply l.fails
  intro e me g
  rcases q with q|q
  · have m := l.prior x w (by linarith [md.pos wy]) e me g
    linarith [l.upper w y e me g,me.tri x y w,me.symm y w]
  have m := l.prior w y (by linarith [md.pos hw.symm]) e me g
  linarith [l.upper x w e me g,me.tri w x y,me.symm x w]

end Recover
