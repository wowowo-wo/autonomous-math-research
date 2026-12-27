import R012Sides
namespace Strand
open Cell
variable {p n : Nat} {m : Int} (T : Tracks n p m)

-- A successor of a thread uses the right child of its left parent x
-- or the left child of its right parent y.
def compatible (x y a b : Cell) : Bool :=
   holds (if out a = 1 then y else x) a &&
   decide (entry b = out a) &&
   match next 14 x y with
   | some z => holds z b
   | none => false

abbrev event (a b : Cell) := a = B ∧ b = A
def mark (a : Cell) : Int := if a = R then 1 else 0
def fuel (a : Cell) : Int := if a = L ∨ a = A then 1 else 0
def label (x y a b : Cell) := decide (
  (¬ event a b → (1 - out a + mark b - mark a) % 2 = 0) ∧
  (event a b → kind y = 0) ∧
  ((out a = 1 → x = E) → ¬event a b → move a = fuel a - fuel b))
def check4 (f : Cell → Cell → Cell → Cell → Bool) :=
 cells.all fun x => cells.all fun y => cells.all fun a => cells.all fun b =>
   !compatible x y a b || f x y a b
theorem local14 {x y a b : Cell} (h : compatible x y a b) : label x y a b := by
 have checked : check4 label := by decide +kernel
 have hv := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
   checked _ (covered x)) _ (covered y)) _ (covered a)) _ (covered b)
 simpa [h] using hv

def Tracks.colour (i t : Nat) : Int := (T.j i t + t + mark (T.a i t)) % 2

theorem Tracks.at14 (run : Runs false 14 T.row) {i : Nat} (hi : i ≤ n) (t : Nat) :
    compatible (T.row t (T.j i (t+1))) (T.row t (T.j i (t+1)+1)) (T.a i t) (T.a i (t+1)) := by
 have h : next 14 (T.row t (T.j i (t+1))) (T.row t (T.j i (t+1)+1)) =
       some (T.row (t+1) (T.j i (t+1))) := run t _
 obtain ⟨hj,he⟩ := T.follow i hi t
 unfold compatible
 rw [h]
 refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_,decide_eq_true he⟩,T.atSlot i hi _⟩
 have := exit_val (T.a i t)
 split
 · rw [show T.j i (t+1)+1=T.j i t by omega];exact T.atSlot i hi t
 · rw [show T.j i (t+1)=T.j i t by omega];exact T.atSlot i hi t

theorem Tracks.steady (run : Runs false 14 T.row) {i : Nat} (hi : i ≤ n) (t : Nat)
    (h : ¬event (T.a i t) (T.a i (t+1))) : T.colour i (t+1) = T.colour i t := by
 have hc := (of_decide_eq_true (local14 (T.at14 run hi t))).1 h
 have := (T.follow i hi t).1
 unfold colour
 omega

theorem Tracks.copy (run : Runs false 14 T.row) {i : Nat} (hi : i ≤ n) (t : Nat)
    (h : event (T.a i t) (T.a i (t+1))) :
    i < n ∧ T.colour i (t+1) = T.colour (i+1) t ∧ T.colour i t ≠ T.colour (i+1) t := by
 have hc := (of_decide_eq_true (local14 (T.at14 run hi t))).2.1 h
 obtain ⟨ha,hb⟩ := h
 have hj := (T.follow i hi t).1
 rw [ha,show out B = 0 by rfl,Int.sub_zero] at hj
 rw [hj] at hc
 obtain ⟨u,hu⟩ := occurs (T.row t (T.j i t+1)) (by intro e; rw [e] at hc; contradiction)
 obtain ⟨k,hk,hjk,hak⟩ := T.cover _ _ _ hu
 have hik : i < k := by
   apply Classical.byContradiction; intro hn
   have := T.width (show k ≤ i by omega) hi t;omega
 have hs := T.sorted i (i+1) (by omega) (by omega) t
 rw [ha,show entry B = 1 by rfl] at hs
 have hw := T.width (show i+1 ≤ k by omega) hk t
 have := slot_val (T.a (i+1) t)
 have e : T.j (i+1) t = T.j i t + 1 := by omega
 have hh := T.atSlot (i+1) (by omega) t
 rw [e] at hh
 have hm : ∀ a b, kind a = 0 → holds a b → mark b = 0 := by
   intro a b; cases a <;> cases b <;> decide
 have hm' := hm _ _ hc hh
 unfold colour
 rw [hj,ha,hb,e,hm',show mark A = 0 by rfl,show mark B = 0 by rfl]
 omega
end Strand

namespace Strand
open Cell
variable {p n : Nat} {m : Int} (T : Tracks n p m)

theorem Tracks.noEvent (run : Runs false 14 T.row) (hp : 0 < p) (k : Nat) :
   ∀ i ≤ n, n ≤ i + k → ∀ t, ¬ event (T.a i t) (T.a i (t+1)) := by
 induction k with
 | zero =>
   intro i hi h t he
   have := (T.copy run hi t he).1; omega
 | succ k ih =>
   intro i hi h t he
   obtain ⟨hlt,hc,_⟩ := T.copy run hi t he
   have stable : ∀ u, T.colour (i+1) (u+1) = T.colour (i+1) u :=
     fun u => T.steady run hlt u (ih _ hlt (by omega) u)
   have always : ∀ l, T.colour i (t+1+l) = T.colour (i+1) (t+1+l) := by
     intro l; induction l with
     | zero => exact hc.trans (stable t).symm
     | succ l il =>
       have hn : ¬ event (T.a i (t+1+l)) (T.a i (t+1+l+1)) :=
         fun e => (T.copy run hi _ e).2.2 il
       exact (T.steady run hi _ hn).trans (il.trans (stable _).symm)
   have ep : event (T.a i (t+p)) (T.a i (t+p+1)) := by
     rw [(T.cycle i hi t).2,show t+p+1=t+1+p by omega,(T.cycle i hi (t+1)).2]
     exact he
   have ee := always (p-1)
   rw [show t+1+(p-1)=t+p by omega] at ee
   exact (T.copy run hi _ ep).2.2 ee

theorem Tracks.no14 (run : Runs false 14 T.row) (hp : 0 < p) (hd : 0 < drift p m) : False := by
 have edge : ∀ t, T.d 0 t = fuel (T.a 0 t) - fuel (T.a 0 (t+1)) := by
   intro t
   apply (of_decide_eq_true (local14 (T.at14 run (Nat.zero_le n) t))).2.2
   · intro h
     have := (T.follow 0 (Nat.zero_le n) t).1
     exact T.outside t _ (.inl (by omega))
   · exact T.noEvent run hp n _ (Nat.zero_le n) (by omega) t
 have sum : ∀ k, total (T.d 0) 0 k = fuel (T.a 0 0) - fuel (T.a 0 k) := by
   intro k; induction k with
   | zero => simp [total]
   | succ k ih =>
     rw [total, ih,Nat.zero_add,edge]; omega
 have last := sum p
 rw [T.distance (Nat.zero_le n),show T.a 0 p = T.a 0 0 by simpa using (T.cycle 0 (Nat.zero_le n) 0).2] at last
 omega
end Strand
