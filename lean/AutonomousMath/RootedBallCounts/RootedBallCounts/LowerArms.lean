import RootedBallCounts.LowerCore
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/-! Uniform odd subdivisions. A cell consists of one branch vertex and
three arms of length h+1. Two cells meet by an edge between arm tips,
so the original edge has length 2(h+1)+1. -/

namespace RootedBallCounts.Core

variable {A : Type} {h : ℕ}

abbrev Slot (h : ℕ) := Option (Color × Fin (h+1))
abbrev Site (A : Type) (h : ℕ) := A × Slot h

def tip (h : ℕ) (c : Color) : Slot h := some (c, Fin.last h)
def start (h : ℕ) (c : Color) : Slot h := some (c, 0)
def span (h : ℕ) := 2*(h+1) + 1

def Inside : Slot h → Slot h → Prop
  | none, none => False
  | none, some (_,j) => j.val = 0
  | some (_,i), none => i.val = 0
  | some (b,i), some (c,j) => b = c ∧ (i.val+1 = j.val ∨ j.val+1 = i.val)

theorem Inside.flip {u v : Slot h} (a : Inside u v) : Inside v u := by
  rcases u with _|⟨b,i⟩ <;> rcases v with _|⟨c,j⟩ <;>
    simp only [Inside] at * <;> first | assumption | exact ⟨a.1.symm, a.2.symm⟩

theorem Inside.irrefl (u : Slot h) : ¬ Inside u u := by
  rcases u with _|⟨b,i⟩ <;> simp [Inside]

variable (P Q : Core A)

def link (x y : Site A h) : Prop :=
  x.1 = y.1 ∧ Inside x.2 y.2 ∨
    ∃ c, x.2 = tip h c ∧ y.2 = tip h c ∧ y.1 = P.next x.1 c

def stretched (h : ℕ) : SimpleGraph (Site A h) where
  Adj := P.link
  symm := by
    constructor
    rintro x y (⟨he,hi⟩|⟨c,hx,hy,he⟩)
    · exact Or.inl ⟨he.symm,hi.flip⟩
    · exact Or.inr ⟨c,hy,hx,by rw [he,P.back]⟩
  loopless := by
    constructor
    rintro x (⟨_,hi⟩|⟨c,_,_,he⟩)
    · exact Inside.irrefl _ hi
    · exact P.moves _ _ he.symm

theorem order [Fintype A] (h : ℕ) : Fintype.card (Site A h) =
    Fintype.card A * (3*(h+1)+1) := by
  simp [Site,Slot,Color,Fintype.card_option]

/-- The last traversed color determines whether walking along an arm
approaches the preceding cell. This shifted cost stays nonnegative. -/
def charge (w : List Color) : Slot h → ℕ
  | none => h+1
  | some (c,i) => if w.head? = some c then h+1-(i.val+1) else h+1+(i.val+1)

theorem charge_bound (w : List Color) (s : Slot h) : charge w s ≤ 2*(h+1) := by
  rcases s with _|⟨c,i⟩
  · simp only [charge]; omega
  · simp only [charge]; split <;> omega

theorem charge_inside (w : List Color) {s t : Slot h} (hi : Inside s t) :
    charge w t ≤ charge w s + 1 := by
  rcases s with _|⟨b,i⟩ <;> rcases t with _|⟨c,j⟩ <;>
    simp only [Inside,charge] at *
  · split <;> omega
  · split <;> omega
  · rw [hi.1]
    split <;> omega

theorem charge_cross (w : List Color) (c : Color) (h : ℕ) :
    span h * (popPush c w).length + charge (popPush c w) (tip h c) ≤
      span h * w.length + charge w (tip h c) + 1 := by
  by_cases e : w.head? = some c
  · have hne : w ≠ [] := by intro a; rw [a] at e; contradiction
    have hl : w.length = (popPush c w).length + 1 := by
      simp only [popPush, e, ite_true, List.length_tail]
      have := List.length_pos_of_ne_nil hne
      omega
    rw [hl, Nat.mul_add, Nat.mul_one]
    have := charge_bound (popPush c w) (tip h c)
    unfold span
    omega
  · simp only [popPush,e,ite_false,List.length_cons,tip,charge,List.head?_cons,
      ite_true, Fin.val_last,Nat.mul_add,Nat.mul_one]
    unfold span
    omega

def Reached (a : A) (n : ℕ) (x : Site A h) : Prop :=
  ∃ w, Reduced w ∧ P.read a w = x.1 ∧
    span h * w.length + charge w x.2 ≤ n + 2*(h+1)

variable {P Q}

theorem initial (P : Core A) (x : Site A h) : P.Reached x.1 0 x :=
  ⟨[],trivial,rfl,by simpa using charge_bound [] x.2⟩

theorem Reached.step {a : A} {n : ℕ} {x y : Site A h}
    (hx : P.Reached a n x) (he : (P.stretched h).Adj x y) : P.Reached a (n+1) y := by
  obtain ⟨w,hr,hw,hb⟩ := hx
  rcases he with ⟨e,hi⟩|⟨c,h₁,h₂,e⟩
  · exact ⟨w,hr,hw.trans e,by have := charge_inside w hi; omega⟩
  · refine ⟨popPush c w,reduced_popPush c hr,by rw [read_popPush,hw,e],?_⟩
    rw [h₁] at hb
    rw [h₂]
    have := charge_cross w c h
    omega

/-- The local coding at depth t suffices for every reached vertex. -/
theorem Reached.commute {a b : A} {n t : ℕ} {x : Site A h} {e : Equiv.Perm A}
    (hx : P.Reached a n x) (hc : Chart P Q a b t e)
    (hs : n + 2*(h+1) < span h * t) (c : Color) :
    e (P.next x.1 c) = Q.next (e x.1) c := by
  obtain ⟨w,hr,hw,hb⟩ := hx
  have hl : w.length < t := by
    by_contra hn
    have := Nat.mul_le_mul_left (span h) (Nat.le_of_not_gt hn)
    omega
  rw [← hw]
  exact hc.color hr hl c

end RootedBallCounts.Core
