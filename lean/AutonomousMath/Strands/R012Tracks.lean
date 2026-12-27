import R012Screen
namespace Strand
open Cell

-- Geometry in the direction of travel. Slot 0 is the left incoming slot.
def entry : Cell → Int
 | B | L => 1
 | _ => 0
def out : Cell → Int
 | A | L | C => 1
 | _ => 0
def holds (x a : Cell) := match x with
 | E => false
 | C => decide (a = A ∨ a = B)
 | _ => decide (a = x)
def flip : Cell → Cell
 | A => B
 | B => A
 | L => R
 | R => L
 | x => x

def input (clip : Bool) (x y : Cell) :=
  (if clip && !right x then E else x, if clip && !left y then E else y)
def update (clip : Bool) (r : Nat) (x y : Cell) :=
 let (a,b) := input clip x y
 make (right x) (left y) (turn r a b)
def Runs (clip : Bool) (r : Nat) (row : Nat → Int → Cell) :=
 ∀ t j, update clip r (row t j) (row t (j+1)) = some (row (t+1) j)

-- The threads are indexed from 0 (front) to n (back).
-- Each occupied slot is witnessed, in strict spatial order, by its thread.
structure Tracks (n p : Nat) (m : Int) where
 row : Nat → Int → Cell
 j : Nat → Nat → Int
 a : Nat → Nat → Cell
 atSlot : ∀ i ≤ n, ∀ t, holds (row t (j i t)) (a i t)
 cover : ∀ t z b, holds (row t z) b → ∃ i ≤ n, j i t = z ∧ a i t = b
 sorted : ∀ i k, i < k → k ≤ n → ∀ t, 2*j i t + entry (a i t) < 2*j k t + entry (a k t)
 follow : ∀ i ≤ n, ∀ t, j i (t+1) = j i t - out (a i t) ∧ entry (a i (t+1)) = out (a i t)
 cycle : ∀ i ≤ n, ∀ t, j i (t+p) = j i t - m ∧ a i (t+p) = a i t
 translate : ∀ t z, row (t+p) (z-m) = row t z

theorem slot_val (x : Cell) : 0 ≤ entry x ∧ entry x ≤ 1 := by cases x <;> decide
theorem exit_val (x : Cell) : 0 ≤ out x ∧ out x ≤ 1 := by cases x <;> decide
theorem occurs (x : Cell) (h : x ≠ E) : ∃ a, holds x a := by
 cases x <;> first | contradiction | exact ⟨A, rfl⟩ | exact ⟨B, rfl⟩ | exact ⟨L,rfl⟩ | exact ⟨R,rfl⟩
theorem occ_valid (x u : Cell) (h : holds x u) :
  u ≠ E ∧ u ≠ C ∧ x ≠ E ∧ move x = move u := by
 cases x <;> cases u <;> first | contradiction | decide

variable {p n : Nat} {m : Int} (T : Tracks n p m)
def Tracks.pos (i t : Nat) := 2*T.j i t + t + entry (T.a i t)
def Tracks.d (i t : Nat) := move (T.a i t)
def drift (p : Nat) (m : Int) := 2*m - p
theorem Tracks.speed {i : Nat} (hi : i ≤ n) (t : Nat) :
    T.d i t = T.pos i t - T.pos i (t+1) := by
 obtain ⟨h,e⟩ := T.follow i hi t
 have hm : ∀ v : Cell, v ≠ E → v ≠ C → move v = entry v + out v - 1 := by
   intro v; cases v <;> simp [move,entry,out]
 obtain ⟨ne,nc,_⟩ := occ_valid _ _ (T.atSlot i hi t)
 unfold d pos
 rw [h,e,hm _ ne nc]
 omega

theorem Tracks.distance {i : Nat} (hi : i ≤ n) (t : Nat) :
    total (T.d i) t p = drift p m := by
 have aux : ∀ k, total (T.d i) t k = T.pos i t - T.pos i (t+k) := by
   intro k; induction k with
   | zero => simp [total]
   | succ k ih =>
     rw [total,ih,T.speed hi,show t+(k+1)=t+k+1 by omega]; omega
 rw [aux]
 unfold pos drift
 rw [(T.cycle i hi t).1,(T.cycle i hi t).2]
 omega

theorem Tracks.width {i k : Nat} (h : i ≤ k) (hk : k ≤ n) (t : Nat) :
    T.j i t ≤ T.j k t := by
 by_cases e : i = k
 · subst i; omega
 have := T.sorted i k (by omega) hk t
 have := slot_val (T.a i t)
 have := slot_val (T.a k t)
 omega

theorem Tracks.outside (t : Nat) (z : Int) (h : z < T.j 0 t ∨ T.j n t < z) : T.row t z = E := by
 apply Classical.byContradiction
 intro hn
 obtain ⟨u,hu⟩ := occurs _ hn
 obtain ⟨i,hi,he,_⟩ := T.cover _ _ _ hu
 have := T.width (Nat.zero_le i) hi t
 have := T.width hi (Nat.le_refl n) t
 omega

theorem Tracks.front (t : Nat) : T.row t (T.j 0 t) = T.a 0 t ∨
   T.row t (T.j 0 t) = C ∧ T.a 0 t = A := by
 have h := T.atSlot 0 (Nat.zero_le n) t
 cases e : T.row t (T.j 0 t) <;> rw [e] at h <;> simp [holds] at h ⊢
 all_goals first | exact h.symm | skip
 rcases h with a|b
 · exact Or.inr a
 obtain ⟨i,hi,he,ha⟩ := T.cover t (T.j 0 t) A (by rw [e];rfl)
 by_cases ht : i = 0
 · subst i; rw [ha] at b; contradiction
 have hs := T.sorted 0 i (by omega) hi t
 rw [he,ha,b] at hs
 simp [entry] at hs; omega

theorem Tracks.back (t : Nat) : T.row t (T.j n t) = T.a n t ∨
   T.row t (T.j n t) = C ∧ T.a n t = B := by
 have h := T.atSlot n (Nat.le_refl n) t
 cases e : T.row t (T.j n t) <;> rw [e] at h <;> simp [holds] at h ⊢
 all_goals first | exact h.symm | skip
 rcases h with a|b
 · obtain ⟨i,hi,he,ha⟩ := T.cover t (T.j n t) B (by rw [e];rfl)
   by_cases ht : i = n
   · subst i; rw [ha] at a; contradiction
   have hs := T.sorted i n (by omega) (Nat.le_refl n) t
   rw [he,ha,a] at hs
   simp [entry] at hs; omega
 · exact Or.inr b
end Strand
