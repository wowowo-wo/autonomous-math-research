import R012Tracks
namespace Strand
open Cell
variable {p n r : Nat} {m : Int} (T : Tracks n p m)
def table (f : Nat → Cell → Cell → Bool) :=
 (List.range 512).all fun k => cells.all fun x => cells.all (f k x)
theorem tab {f : Nat → Cell → Cell → Bool} (h : table f) (hr : r < 512) (x y : Cell) :
  f r x y := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp h _ (List.mem_range.mpr hr)) _ (covered x)) _ (covered y)

theorem mir (hr : r < 512) (x y : Cell) :
    next (mirror r) (flip y) (flip x) = (next r x y).map flip := by
 let f := fun k a b => decide (next (mirror k) (flip b) (flip a) = (next k a b).map flip)
 have h : table f := by native_decide
 exact of_decide_eq_true (tab h hr x y)

theorem Tracks.backShift (t : Nat) : T.j n (t+1) =
   if right (T.row t (T.j n t)) then T.j n t else T.j n t - 1 := by
 rw [(T.follow n (Nat.le_refl n) t).1]
 rcases T.back t with h|⟨h,b⟩
 · rw [h]
   obtain ⟨ne,nc,_⟩ := occ_valid _ _ (T.atSlot n (Nat.le_refl n) t)
   cases e : T.a n t <;> simp_all [out,right]
 · simp [h,b,out,right]
theorem Tracks.frontShift (t : Nat) : T.j 0 (t+1) =
   if right (flip (T.row t (T.j 0 t))) then T.j 0 t - 1 else T.j 0 t := by
 rw [(T.follow 0 (Nat.zero_le n) t).1]
 rcases T.front t with h|⟨h,b⟩
 · rw [h]
   cases e : T.a 0 t <;> simp [out,right,flip]
 · simp [h,b,out,right,flip]

def Tracks.tail (run : Runs false r T.row) : Edge r p where
 row t i := T.row t (T.j n t - i)
 per := by
   intro i t; dsimp only
   rw [(T.cycle n (Nat.le_refl n) t).1,show T.j n t - m - ↑i = T.j n t - ↑i - m by omega,T.translate]
 bound := by
   intro t
   refine ⟨(T.j n t - T.j 0 t + 1).toNat,fun i hi => T.outside t _ (.inl ?_)⟩
   omega
 last := by
   intro t; simp only [Int.ofNat_zero,Int.sub_zero]
   exact (occ_valid _ _ (T.atSlot n (Nat.le_refl n) t)).2.2.1
 endStep := by
   intro t
   have h : next r (T.row t (T.j n t)) (T.row t (T.j n t+1)) = some (T.row (t+1) (T.j n t)) := run t _
   rw [T.outside t (T.j n t+1) (.inr (by omega))] at h
   simp only [Int.ofNat_zero,Int.sub_zero,h]
   have hs := T.backShift t
   split <;> rename_i e
   · rw [ite_eq_left e] at hs; rw [hs]
   · rw [ite_eq_right e] at hs; exact congrArg some (T.outside _ _ (.inr (by omega)))
 step := by
   intro t i
   have h : next r (T.row t (T.j n t - ↑(i+1))) (T.row t (T.j n t - ↑(i+1) + 1)) =
       some (T.row (t+1) (T.j n t - ↑(i+1))) := run t _
   rw [show T.j n t - ↑(i+1) + 1 = T.j n t - i by omega] at h
   simp only [Int.ofNat_zero,Int.sub_zero,h,T.backShift t]
   split <;> simp <;> congr 1 <;> omega

def Tracks.head (hr : r < 512) (run : Runs false r T.row) : Edge (mirror r) p where
 row t i := flip (T.row t (T.j 0 t + i))
 per := by
   intro i t; dsimp only
   rw [(T.cycle 0 (Nat.zero_le n) t).1,show T.j 0 t - m + ↑i = T.j 0 t + ↑i - m by omega,T.translate]
 bound := by
   intro t
   refine ⟨(T.j n t - T.j 0 t + 1).toNat,?_⟩
   intro i hi
   rw [T.outside t _ (.inr (by omega))];rfl
 last := by
   intro t; simp only [Int.ofNat_zero,Int.add_zero]
   have he := (occ_valid _ _ (T.atSlot 0 (Nat.zero_le n) t)).2.2.1
   cases e : T.row t (T.j 0 t) <;> simp_all [flip]
 endStep := by
   intro t
   have h : next r (T.row t (T.j 0 t-1)) (T.row t (T.j 0 t-1+1)) = some (T.row (t+1) (T.j 0 t-1)) := run t _
   rw [T.outside t _ (.inl (by omega)),show T.j 0 t-1+1 = T.j 0 t by omega] at h
   simp only [Int.ofNat_zero,Int.add_zero]
   rw [show E = flip E by rfl,mir hr,h]
   have hs := T.frontShift t
   split <;> rename_i e
   · rw [ite_eq_left e] at hs;rw [hs];rfl
   · rw [ite_eq_right e] at hs
     rw [T.outside (t+1) _ (.inl (by omega))];rfl
 step := by
   intro t i
   have h : next r (T.row t (T.j 0 t + i)) (T.row t (T.j 0 t + i + 1)) =
       some (T.row (t+1) (T.j 0 t + i)) := run t _
   rw [mir hr,show T.j 0 t + ↑(i+1) = T.j 0 t + i + 1 by omega,h]
   simp only [Int.ofNat_zero,Int.add_zero,T.frontShift t, Option.map_some]
   split <;> simp <;> congr 2 <;> omega
end Strand
