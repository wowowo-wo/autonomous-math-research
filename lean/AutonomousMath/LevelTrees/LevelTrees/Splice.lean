import LevelTrees.Device

/-! # Replacing one edge while preserving strict cuts -/

namespace LevelTrees
open Finset
open scoped Classical
noncomputable section
variable {V E U J : Type} [Fintype J] {H D : ℝ} {B h : ℕ}
  (N : Net V E) (e : E) (A : Device U J H D B h)

abbrev Remaining {E : Type} (e : E) := {j : E // j ≠ e}

namespace Net

def side (x : V) : Bool := decide (N.c e x ≠ N.c e (N.l e))

theorem left_side : N.side e (N.l e) = false := by simp [side]

theorem right_side : N.side e (N.r e) = true := by
  simp [side,Ne.symm ((N.basis e e).mpr rfl)]

theorem side_eq {x y : V} : N.side e x = N.side e y ↔ N.c e x = N.c e y := by
  unfold side
  cases N.c e (N.l e) <;> cases N.c e x <;> cases N.c e y <;> decide

def plug : U ⊕ Bool → V ⊕ U
  | .inl u => .inr u
  | .inr false => .inl (N.l e)
  | .inr true => .inl (N.r e)

def oldCut (i : Remaining e) : V ⊕ U → Bool
  | .inl x => N.c i x
  | .inr _ => N.c i (N.l e)

def newCut (j : J) : V ⊕ U → Bool
  | .inl x => A.N.c j (.inr (N.side e x))
  | .inr u => A.N.c j (.inl u)

theorem old_plug (i : Remaining e) (x : U ⊕ Bool) :
    N.oldCut e i (N.plug e x) = N.c i (N.l e) := by
  rcases x with x|(_|_)
  · rfl
  · rfl
  · exact (not_ne_iff.mp (mt (N.basis i e).mp i.property)).symm

theorem new_plug (j : J) (x : U ⊕ Bool) :
    N.newCut e A j (N.plug e x) = A.N.c j x := by
  rcases x with x|(_|_)
  · rfl
  · simp [plug, newCut, left_side]
  · simp [plug, newCut, right_side]

theorem side_old (i : Remaining e) : N.side e (N.l i) = N.side e (N.r i) :=
  (N.side_eq e).mpr (not_ne_iff.mp (mt (N.basis e i).mp (Ne.symm i.property)))

def splice (he : N.w e = H) : Net (V ⊕ U) (Remaining e ⊕ J) where
  l := Sum.elim (fun i => .inl (N.l i)) (fun j => N.plug e (A.N.l j))
  r := Sum.elim (fun i => .inl (N.r i)) (fun j => N.plug e (A.N.r j))
  w := Sum.elim (fun i => N.w i) A.N.w
  c := Sum.elim (N.oldCut e) (N.newCut e A)
  extra x y a := (∃ u v, N.extra u v a ∧ x = .inl u ∧ y = .inl v) ∨
    (∃ u v, A.N.extra u v a ∧ x = N.plug e u ∧ y = N.plug e v)
  pos i := by cases i with
    | inl i => exact N.pos i
    | inr j => exact A.N.pos j

  basis := by
    rintro (i|i) (j|j) <;> simp only [Sum.elim_inl, Sum.elim_inr]
    · simp only [oldCut, N.basis, Sum.inl.injEq, Subtype.val_inj]
    · simp [old_plug]
    · simp [newCut, N.side_old e j]
    · simp [new_plug, A.N.basis]
  span := by
    intro g hh
    have dev : ∀ x y, g (N.plug e x) = g (N.plug e y) :=
      A.N.span (fun x => g (N.plug e x)) (fun j => hh (.inr j))
    have old : ∀ x y, g (.inl x) = g (.inl y) := by
      apply N.span (fun x => g (.inl x))
      intro i
      by_cases h : i = e
      · subst i
        exact dev (L U) (R U)
      exact hh (.inl ⟨i,h⟩)
    have all (x : V ⊕ U) : g x = g (.inl (N.l e)) := by
      cases x with
      | inl x => exact old x _
      | inr x => exact dev (.inl x) (L U)
    exact fun x y => (all x).trans (all y).symm

  strict := by
    rintro _ _ _ (⟨u,v,hx,rfl,rfl⟩|⟨u,v,hx,rfl,rfl⟩) (i|j) hc
    · exact N.strict hx i hc
    · have h : N.c e u ≠ N.c e v :=
        fun q => hc (congrArg (fun z => A.N.c j (.inr z)) ((N.side_eq e).mpr q))
      exact le_trans (add_le_add (A.small j) le_rfl) (he ▸ N.strict hx e h)
    · exact False.elim (hc ((N.old_plug e i u).trans (N.old_plug e i v).symm))
    · exact A.N.strict hx j (fun q =>
        hc ((N.new_plug e A j u).trans (q.trans (N.new_plug e A j v).symm)))
  extra_pos := by
    rintro _ _ _ (⟨_,_,hx,_,_⟩|⟨_,_,hx,_,_⟩)
    · exact N.extra_pos hx
    · exact A.N.extra_pos hx

end Net

end
end LevelTrees
