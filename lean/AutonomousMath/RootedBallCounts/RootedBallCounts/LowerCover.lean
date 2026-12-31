import RootedBallCounts.LowerFrame
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators

/-! Connected permutation covers. The spanning tree lifts sheet by sheet.
One extra edge cycles the sheets and every other chord can be assigned
an arbitrary permutation independently. -/

namespace RootedBallCounts.Core.Frame

open scoped Classical
variable {A : Type} [Fintype A] {P : Core A} {F : Frame P} {d : F.Index} {m : ℕ}

abbrev Code {F : Frame P} (d : F.Index) (m : ℕ) := F.Other d → Equiv.Perm (Fin m)

noncomputable def action (f : Code d m) (i : F.Index) : Equiv.Perm (Fin m) :=
  if h : i = d then finRotate m else f ⟨i,h⟩

noncomputable def shift (f : Code d m) (e : Port A) : Equiv.Perm (Fin m) :=
  if h : F.Chord e then action f ⟨e,h⟩
  else if h' : F.Chord (flip P e) then (action f ⟨flip P e,h'⟩).symm
  else Equiv.refl _

theorem shift_reverse (f : Code d m) (e : Port A) :
    shift f (flip P e) = (shift f e).symm := by
  by_cases h : F.Chord e
  · simp [shift,h,F.unique _ h,twice]
  · by_cases h' : F.Chord (flip P e)
    · simp [shift,h,h']
    · simp [shift,h,h',twice]

theorem shift_tree (f : Code d m) (a : A) (ha : a ≠ F.root) :
    shift f (a,F.parent a) = Equiv.refl _ := by
  have hn : ¬ F.Chord (a,F.parent a) := fun h =>
    h.1.elim ha (fun he => he rfl)
  have hr : ¬ F.Chord (flip P (a,F.parent a)) := by
    intro h
    have h' := h.2.1
    rw [twice] at h'
    exact h'.elim ha (fun he => he rfl)
  simp [shift,hn,hr]

theorem shift_chord (f : Code d m) (i : F.Index) :
    shift f i.val = action f i := by simp [shift,i.property]

theorem shift_cycle (f : Code d m) : shift f d.val = finRotate m := by
  rw [shift_chord]
  simp [action]

theorem shift_free (f : Code d m) (i : F.Other d) : shift f i.val.val = f i := by
  rw [shift_chord]
  simp [action,i.property]

noncomputable def cover (f : Code d m) : Core (A × Fin m) where
  next x c := (P.next x.1 c,shift f (x.1,c) x.2)
  back x c := by
    refine Prod.ext (P.back _ _) ?_
    change shift f (flip P (x.1,c)) (shift f (x.1,c) x.2) = x.2
    rw [shift_reverse,Equiv.symm_apply_apply]
  moves x c e := P.moves _ _ (congrArg Prod.fst e)
  separate x _ _ e := P.separate _ (congrArg Prod.fst e)

theorem cover_read (f : Code d m) (x : A × Fin m) (w : List Color) :
    ((cover f).read x w).1 = P.read x.1 w := by
  induction w with
  | nil => rfl
  | cons c w ih => exact congrArg (fun a => P.next a c) ih

theorem cover_free {t : ℕ} (h : P.Free t) (f : Code d m) : (cover f).Free t := by
  intro x u v hu hv ul vl e
  apply h x.1 u v hu hv ul vl
  rw [← cover_read f x,← cover_read f x,e]

/-- The parent edges and the single cycling chord suffice for propagation. -/
theorem spread (d : F.Index) (U : A × Fin m → Prop)
    (tree : ∀ a, a ≠ F.root → ∀ i, U (a,i) ↔ U (P.next a (F.parent a),i))
    (cycle : ∀ i, U (d.val.1,i) ↔ U (P.next d.val.1 d.val.2,finRotate m i))
    (x y : A × Fin m) : U x ↔ U y := by
  have cell (i : Fin m) (a : A) : U (a,i) ↔ U (F.root,i) := by
    suffices ∀ n b, F.rank b = n → (U (b,i) ↔ U (F.root,i)) from this _ a rfl
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro b he
      by_cases hb : b = F.root
      · rw [hb]
      · exact (tree b hb i).trans (ih _ ((F.down b hb).trans_eq he) _ rfl)
  have cycling (i : Fin m) : U (F.root,i) ↔ U (F.root,finRotate m i) :=
    ((cell i _).symm.trans (cycle i)).trans (cell _ _)
  have iter (n : ℕ) : U (F.root,x.2) ↔ U (F.root,(finRotate m)^[n] x.2) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (cycling _)
  have hh := iter (y.2 - x.2).val
  have : NeZero m := x.2.neZero
  rw [← finCycle_eq_finRotate_iterate,finCycle_apply,add_sub_cancel] at hh
  exact ((cell _ _).trans hh).trans (cell _ _).symm

theorem tree_next (f : Code d m) (a : A) (ha : a ≠ F.root) (i : Fin m) :
    (cover f).next (a,i) (F.parent a) = (P.next a (F.parent a),i) := by
  change (_,shift f (a,F.parent a) i) = _
  rw [shift_tree f a ha]
  rfl

theorem cycle_next (f : Code d m) (i : Fin m) :
    (cover f).next (d.val.1,i) d.val.2 = (P.next d.val.1 d.val.2,finRotate m i) := by
  change (_,shift f d.val i) = _
  rw [shift_cycle]

theorem cover_joined (f : Code d m) : (cover f).Joined := by
  intro x y
  let U (z) := ∃ w, (cover f).read x w = z
  have step (z) (c) : U z → U ((cover f).next z c) := by
    rintro ⟨w,hw⟩
    exact ⟨c::w,by rw [read,hw]⟩
  have bi (z) (c) : U z ↔ U ((cover f).next z c) := by
    exact ⟨step z c,fun h => by simpa only [Core.back] using step _ c h⟩
  refine (spread d U ?_ ?_ x y).mp ⟨[],rfl⟩
  · intro a ha i
    rw [← tree_next f a ha i]
    exact bi _ _
  · intro i
    rw [← cycle_next f i]
    exact bi _ _

end RootedBallCounts.Core.Frame
