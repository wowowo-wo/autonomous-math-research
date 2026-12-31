import RootedBallCounts.LowerReflect
import RootedBallCounts.LowerPaths

/-! The orbit of the three transformations has at most N^9 elements.
Represent a transformation by its values on the three coordinate vectors. -/

namespace RootedBallCounts.Core.Reflection

open scoped Classical
variable {N t : ℕ}

abbrev Point (N : ℕ) := Set.range (act N)

def basis (N : ℕ) (j : Color) : Vec N := fun i => if j = i then 1 else 0

def linear (q : Color → Vec N) (x : Vec N) : Vec N := fun i =>
  x 0 * q 0 i + x 1 * q 1 i + x 2 * q 2 i

private theorem lin_step (c : Color) (q : Color → Vec N) (x : Vec N) :
    alter c (linear q x) = linear (fun j => alter c (q j)) x := by
  funext i
  by_cases h : i = c
  · subst i
    simp only [alter,linear,ite_true]
    grind
  · simp only [alter,linear,h,ite_false]

theorem act_linear (w : List Color) (x : Vec N) :
    act N w x = linear (fun j => act N w (basis N j)) x := by
  induction w with
  | nil =>
    funext i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 :=
      (by decide : ∀ i : Color, i = 0 ∨ i = 1 ∨ i = 2) i
    rcases hi with rfl|rfl|rfl <;> simp [linear,basis,act]
  | cons c w ih =>
    change alter c (act N w x) = linear (fun j => alter c (act N w (basis N j))) x
    rw [ih,lin_step]

def coords (z : Point N) (j : Color) : Vec N := z.val (basis N j)

theorem coords_inj : Function.Injective (coords (N := N)) := by
  rintro ⟨_,u,rfl⟩ ⟨_,v,rfl⟩ e
  apply Subtype.ext
  apply Equiv.ext
  intro x
  change act N u x = act N v x
  rw [act_linear u,act_linear v]
  exact congrArg (fun q => linear q x) e

noncomputable instance pointFintype [NeZero N] : Fintype (Point N) :=
  Fintype.ofInjective _ coords_inj

theorem order_le [NeZero N] : Fintype.card (Point N) ≤ N^9 := by
  have h := Fintype.card_le_of_injective _ (coords_inj (N := N))
  simpa only [Vec,Color,Fintype.card_fun,Fintype.card_fin,ZMod.card,← Nat.pow_mul] using h

def origin (N : ℕ) : Point N := ⟨act N [],[],rfl⟩

def changePoint (z : Point N) (c : Color) : Point N :=
  ⟨z.val.trans (step N c),by
    obtain ⟨w,hw⟩ := z.property
    exact ⟨c::w,by rw [hw.symm]; rfl⟩⟩

theorem after_cancel {z : Point N} {u v : List Color}
    (he : z.val.trans (act N u) = z.val.trans (act N v)) : act N u = act N v := by
  apply Equiv.ext
  intro y
  obtain ⟨x,rfl⟩ := z.val.surjective y
  exact DFunLike.congr_fun he x

def graph [NeZero N] (ht : 1 ≤ t) (hn : 4^t < N) : Core (Point N) where
  next := changePoint
  back z c := Subtype.ext (Equiv.ext fun x => alter_twice c (z.val x))
  moves z c e := by
    have he : z.val.trans (act N [c]) = z.val.trans (act N []) := congrArg Subtype.val e
    have h := recover_word hn (u := [c]) (v := []) ⟨by simp,trivial⟩ trivial ht
      (Nat.zero_le _) (after_cancel he)
    contradiction
  separate z c d e := by
    have he : z.val.trans (act N [c]) = z.val.trans (act N [d]) := congrArg Subtype.val e
    have h := recover_word hn (u := [c]) (v := [d]) ⟨by simp,trivial⟩ ⟨by simp,trivial⟩ ht ht
      (after_cancel he)
    exact (List.cons.inj h).1

variable [NeZero N] (ht : 1 ≤ t) (hn : 4^t < N)

theorem read_action (z : Point N) (w : List Color) :
    ((graph ht hn).read z w).val = z.val.trans (act N w) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    change ((graph ht hn).read z w).val.trans (step N c) = _
    rw [ih]
    rfl

theorem graph_free : (graph ht hn).Free t := by
  intro z u v hu hv ul vl e
  apply recover_word hn hu hv ul vl
  apply after_cancel (z := z)
  rw [← read_action ht hn,← read_action ht hn,e]

theorem graph_joined : (graph ht hn).Joined := by
  have ho (z : Point N) : ∃ w, (graph ht hn).read (origin N) w = z := by
    obtain ⟨w,hw⟩ := z.property
    exact ⟨w,Subtype.ext (by rw [read_action]; exact hw)⟩
  have append (u v : List Color) (z : Point N) : (graph ht hn).read z (u++v) =
      (graph ht hn).read ((graph ht hn).read z v) u := by
    induction u with
    | nil => rfl
    | cons c u ih => rw [List.cons_append,read,ih,read]
  have back (w : List Color) (z : Point N) :
      (graph ht hn).read ((graph ht hn).read z w) w.reverse = z := by
    induction w with
    | nil => rfl
    | cons c w ih =>
      rw [List.reverse_cons,append]
      change (graph ht hn).read ((graph ht hn).next
        ((graph ht hn).next ((graph ht hn).read z w) c) c) w.reverse = _
      rw [Core.back,ih]
  intro x y
  obtain ⟨u,rfl⟩ := ho x
  obtain ⟨v,rfl⟩ := ho y
  exact ⟨v ++ u.reverse,by rw [append,back]⟩

end RootedBallCounts.Core.Reflection
