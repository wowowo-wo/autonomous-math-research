import RootedBallCounts.LowerPaths
import Mathlib.Data.Fintype.Sum

/-! Reserve a rooted spanning tree and orient every remaining edge once. -/

namespace RootedBallCounts.Core
open scoped Classical
variable {A : Type} {P : Core A}

structure Frame (P : Core A) where
  root : A
  parent : A → Color
  rank : A → ℕ
  down : ∀ a, a ≠ root → rank (P.next a (parent a)) < rank a

namespace Frame

theorem exists_frame (hp : P.Joined) (a : A) : Nonempty (Frame P) := by
  have exists_word (x : A) : ∃ n, ∃ w : List Color, w.length = n ∧ P.read a w = x := by
    obtain ⟨w,hw⟩ := hp a x
    exact ⟨_,w,rfl,hw⟩
  let r (x) := Nat.find (exists_word x)
  have prev (x : A) : ∃ c, x ≠ a → r (P.next x c) < r x := by
    obtain ⟨w,hw,hx⟩ := Nat.find_spec (exists_word x)
    cases w with
    | nil => exact ⟨0, fun h => (h hx.symm).elim⟩
    | cons c w =>
      refine ⟨c, fun _ => ?_⟩
      have hb : r (P.next x c) ≤ w.length := by
        apply Nat.find_min' (exists_word _)
        exact ⟨w,rfl,by rw [← hx, read, P.back]⟩
      exact hb.trans_lt (show w.length < r x from by unfold r; rw [← hw]; exact Nat.lt_succ_self _)
  choose f hf using prev
  exact ⟨⟨a,f,r,hf⟩⟩

abbrev Port (A : Type) := A × Color

def flip (P : Core A) (e : Port A) : Port A := (P.next e.1 e.2, e.2)

theorem twice (P : Core A) (e : Port A) : flip P (flip P e) = e :=
  Prod.ext (P.back _ _) rfl

theorem moves (P : Core A) (e : Port A) : flip P e ≠ e :=
  fun h => P.moves _ _ (congrArg Prod.fst h)

variable (F : Frame P) [Fintype A]

noncomputable def number (A : Type) [Fintype A] : Port A ≃ Fin (Fintype.card (Port A)) :=
  Fintype.equivFin _

def Chord (e : Port A) : Prop :=
  (e.1 = F.root ∨ e.2 ≠ F.parent e.1) ∧
  ((flip P e).1 = F.root ∨ (flip P e).2 ≠ F.parent (flip P e).1) ∧
  number A e < number A (flip P e)

theorem unique (e : Port A) (h : F.Chord e) : ¬ F.Chord (flip P e) := by
  intro h'
  have hx := h'.2.2
  rw [twice] at hx
  exact lt_asymm h.2.2 hx

theorem exists_index (e : Port A) :
    (∃ a, (a,F.parent a) = e ∨ flip P (a,F.parent a) = e) ∨
    (∃ d : {u // F.Chord u}, d.val = e ∨ flip P d.val = e) := by
  by_cases h₁ : e.1 = F.root ∨ e.2 ≠ F.parent e.1
  · by_cases h₂ : (flip P e).1 = F.root ∨ (flip P e).2 ≠ F.parent (flip P e).1
    · right
      have hn := (number A).injective.ne (moves P e)
      rcases lt_or_gt_of_ne hn with hl|hl
      · exact ⟨⟨flip P e,h₂,by rw [twice]; exact h₁,
          by rw [twice]; exact hl⟩,Or.inr (twice P e)⟩
      · exact ⟨⟨e,h₁,h₂,hl⟩,Or.inl rfl⟩
    · have he : (flip P e).2 = F.parent (flip P e).1 :=
        by_contra fun h => h₂ (Or.inr h)
      left
      exact ⟨(flip P e).1,Or.inr ((congrArg (flip P) (show ((flip P e).1, F.parent (flip P e).1) = flip P e from Prod.ext rfl he.symm)).trans (twice P e))⟩
  · have he : e.2 = F.parent e.1 := by_contra fun h => h₁ (Or.inr h)
    exact Or.inl ⟨e.1,Or.inl (Prod.ext rfl he.symm)⟩

abbrev Index := {e : Port A // F.Chord e}

theorem index_bound : Fintype.card A ≤ 2 * Fintype.card F.Index := by
  let f : (A ⊕ F.Index) → Port A :=
    Sum.elim (fun x => (x,F.parent x)) Subtype.val
  let g : (A ⊕ F.Index) × Bool → Port A :=
    fun u => if u.2 then flip P (f u.1) else f u.1
  have hg : Function.Surjective g := by
    intro e
    rcases F.exists_index e with ⟨a,h|h⟩|⟨d,h|h⟩
    · exact ⟨(.inl a,false),h⟩
    · exact ⟨(.inl a,true),h⟩
    · exact ⟨(.inr d,false),h⟩
    · exact ⟨(.inr d,true),h⟩
  have h := Fintype.card_le_of_surjective _ hg
  simp only [Port,Color,Fintype.card_prod,Fintype.card_fin,Fintype.card_sum,
    Fintype.card_bool] at h
  omega

include F in
theorem three : 3 ≤ Fintype.card A := by
  simpa [Color] using Fintype.card_le_of_injective _ (P.separate F.root)

theorem index_exists : Nonempty F.Index :=
  Fintype.card_pos_iff.mp (by have := F.index_bound; have := F.three; omega)

abbrev Other (d : F.Index) := {i : F.Index // i ≠ d}

theorem other_bound (d : F.Index) : Fintype.card A ≤ 4 * Fintype.card (F.Other d) := by
  have h : Fintype.card (F.Other d) = Fintype.card F.Index - 1 := by
    unfold Other
    rw [Fintype.card_subtype_compl (fun i => i = d), Fintype.card_subtype_eq]
  have := F.index_bound
  have := F.three
  omega

end Frame
end RootedBallCounts.Core
