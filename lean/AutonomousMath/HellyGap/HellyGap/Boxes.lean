import HellyGap.Coordinates
import Mathlib.Data.Fintype.Lattice

/-! # An enclosing ball of radius at most half the diameter plus one

First choose the highest row allowed by the second coordinates. The first
and third coordinate intervals, translated into this row, are at most two
units apart. Enlarging each interval by one gives an integer point. If it
has the wrong parity, it lies strictly between the sides of the triangle
and can be moved vertically by one to a row with the same shift.
-/

namespace HellyGap

/-- Select the highest permissible row. Centers of minimum radius lie
no higher than twice this row. The first and third coordinate intervals
for each point also meet the corresponding side constraints. -/
private theorem row_bounds {k r s : Nat} {p o : Point} (hp : Valid k p)
    (ho : Valid k o) (hl : o.2+s ≤ p.2+r) (hd : distance p o ≤ r+s)
    {Y : Int} (hY : Y = min (top k : Int) (o.2 + s)) :
    p.2-r ≤ Y ∧ Y ≤ p.2+r ∧ (r ≤ s → p.2 ≤ 2*Y) ∧
    p.1-r ≤ Y ∧ -Y ≤ p.1+r ∧ z p-r ≤ Y+rise Y ∧ -Y+rise Y ≤ z p+r := by
  have hb := distance_le.mp hd
  unfold Valid at hp ho
  have hro := rise_mono (show o.2 ≤ Y by omega)
  unfold z at hb ⊢
  have hleft : z p-r ≤ Y+rise Y := by
    unfold z
    by_cases ha : p.2 ≤ Y
    · have := rise_mono ha
      omega
    omega
  unfold z at hleft
  by_cases ha : p.2 ≤ Y
  · have := rise_lipschitz ha
    omega
  have := rise_mono (show Y ≤ p.2 by omega)
  omega

/-- Opposite endpoints of the two translated intervals differ by at
most two. The case of a row much higher than both points uses the
sides of the triangle in addition to the diameter bound. -/
private theorem shift_bound {k r s : Nat} {p q : Point} (hp : Valid k p)
    (hq : Valid k q) (hd : distance p q ≤ r+s)
    {Y : Int} (hYp : Y ≤ p.2+r) (hYq : Y ≤ q.2+s) :
    rise Y ≤ z p+r - (q.1-s) + 2 := by
  have hb := distance_le.mp hd
  unfold Valid at hp hq
  unfold z at hb ⊢
  let M := max p.2 q.2
  have hM : M = max p.2 q.2 := rfl
  have hdbl := rise_double_bound (y := M) (by omega)
  by_cases hs : Y ≤ 2*M+1
  · have hh := rise_mono hs
    have hm : rise M = rise p.2 ∨ rise M = rise q.2 := by
      by_cases hl : p.2 ≤ q.2
      · exact Or.inr (congrArg rise (by omega))
      exact Or.inl (congrArg rise (by omega))
    omega
  have hhigh := rise_lipschitz (show 2*M+1 ≤ Y by omega)
  have hgap := rise_lipschitz (show p.2 ≤ M by omega)
  omega

/-- Once the enlarged intervals meet in the row, a vertical unit
move to a flat neighbor suffices to repair the parity. -/
private theorem box_point {k : Nat} {Y lx ux lz uz : Int}
    (h0 : 0 ≤ Y) (ht : Y ≤ top k)
    (hx : lx ≤ ux) (hz : lz ≤ uz)
    (hxl : lx ≤ Y) (hxu : -Y ≤ ux)
    (hzl : lz ≤ Y+rise Y) (hzu : -Y+rise Y ≤ uz)
    (hdown : lz-ux ≤ rise Y+2) (hup : rise Y ≤ uz-lx+2) :
    ∃ w, Valid k w ∧ Y-1 ≤ w.2 ∧ w.2 ≤ Y+1 ∧
      lx-1 ≤ w.1 ∧ w.1 ≤ ux+1 ∧ lz-1 ≤ z w ∧ z w ≤ uz+1 := by
  obtain ⟨x,hx⟩ : ∃ x, -Y ≤ x ∧ x ≤ Y ∧ lx-1 ≤ x ∧ x ≤ ux+1 ∧
      lz-1 ≤ x+rise Y ∧ x+rise Y ≤ uz+1 :=
    ⟨max (-Y) (max (lx-1) (lz-rise Y-1)), by omega⟩
  by_cases he : (x-Y)%2 = 0
  · exact ⟨(x,Y), by simp only [Valid,z]; omega⟩
  obtain ⟨b,hb,hbt,hby,hr⟩ := flat_neighbor h0 ht
  exact ⟨(x,b), by simp only [Valid,z]; omega⟩

/-- A compatible finite family with at most one larger radius has
a solution with additive error one. For the radii condition, if
two distinct indices are chosen, at least one has minimum radius. -/
theorem enclosing_family {k : Nat} {I : Type} [Finite I] [Nonempty I]
    (p : I → Point) (hp : ∀ i, Valid k (p i)) (r : I → Nat)
    (hex : ∀ i j o, i = j ∨ r i ≤ r o ∨ r j ≤ r o)
    (hd : ∀ i j, distance (p i) (p j) ≤ r i+r j) :
    ∃ w, Valid k w ∧ ∀ i, distance (p i) w ≤ r i+1 := by
  obtain ⟨o,ho⟩ := Finite.exists_min (fun i => (p i).2+r i)
  obtain ⟨a,ha⟩ := Finite.exists_max (fun i => (p i).1-r i)
  obtain ⟨b,hb⟩ := Finite.exists_min (fun i => (p i).1+r i)
  obtain ⟨c,hc⟩ := Finite.exists_max (fun i => z (p i)-r i)
  obtain ⟨d,hdd⟩ := Finite.exists_min (fun i => z (p i)+r i)
  let Y := min (top k : Int) ((p o).2 + r o)
  have h0 : 0 ≤ Y := by have := (hp o).1; unfold Y; omega
  have ht : Y ≤ top k := by unfold Y; omega
  have hr (i : I) := row_bounds (hp i) (hp o) (ho i) (hd i o) (Y := Y) rfl
  have hdown : z (p c)-r c - ((p b).1+r b) ≤ rise Y+2 := by
    have hcb := distance_le.mp (hd c b)
    have hdbl := rise_double_bound h0
    unfold z at hcb ⊢
    rcases hex c b o with he|hmin|hmin
    · subst b
      have htc := (hr c).1
      by_cases hs : Y ≤ (p c).2
      · have := rise_lipschitz hs
        omega
      have := rise_mono (show (p c).2 ≤ Y by omega)
      omega
    · have htc := (hr c).2.2.1 hmin
      have := rise_mono (show (p c).2 ≤ 2*Y+1 by omega)
      omega
    · have htb := (hr b).2.2.1 hmin
      have := rise_mono (show (p b).2 ≤ 2*Y+1 by omega)
      omega
  have hup := shift_bound (hp d) (hp a) (hd d a) (hr d).2.1 (hr a).2.1
  obtain ⟨w,hw,hbox⟩ := box_point h0 ht
    (lx := (p a).1-r a) (ux := (p b).1+r b) (lz := z (p c)-r c) (uz := z (p d)+r d)
    (by have := distance_le.mp (hd a b); omega)
    (by have := distance_le.mp (hd c d); omega)
    (hr a).2.2.2.1 (hr b).2.2.2.2.1 (hr c).2.2.2.2.2.1 (hr d).2.2.2.2.2.2
    hdown hup
  refine ⟨w,hw,fun i => distance_le.mpr ?_⟩
  have hia := ha i
  have hib := hb i
  have hic := hc i
  have hid := hdd i
  have hiy := hr i
  omega

/-- A nonempty finite set of diameter at most twice the radius fits
in a ball of radius one larger, with center in the same triangle. -/
theorem enclosing_ball {k : Nat} {I : Type} [Finite I] [Nonempty I]
    (p : I → Point) (hp : ∀ i, Valid k (p i)) (r : Nat)
    (hd : ∀ i j, distance (p i) (p j) ≤ r+r) :
    ∃ w, Valid k w ∧ ∀ i, distance (p i) w ≤ r+1 :=
  enclosing_family p hp (fun _ => r) (fun _ _ _ => .inr (.inl (Nat.le_refl r))) hd

end HellyGap
