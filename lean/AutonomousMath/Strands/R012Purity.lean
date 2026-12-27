import R012Clip
namespace Strand
open Cell
variable {p n r : Nat} {m : Int} {clip : Bool} (T : Tracks n p m)
theorem Tracks.fast (hp : 0 < p) (hf : (p : Int) ≤ drift p m) :
    ∀ t j, T.row t j ≠ R := by
 intro t j he
 obtain ⟨i,hi,_,ha⟩ := T.cover t j R (by rw [he];rfl)
 have d := T.distance hi t
 cases p with
 | zero => contradiction
 | succ p =>
   have upper' : ∀ u, T.d i u ≤ 1 := by
     intro u;unfold Tracks.d;cases T.a i u <;> decide
   have h := upper _ upper' (t+1) p
   rw [shift,show T.d i t = -1 by unfold Tracks.d;rw [ha];rfl] at d
   omega

def Good (clip : Bool) (row : Nat → Int → Cell) (k : Nat) :=
  ∃ q : Nat, q < 512 ∧ q.testBit 4 = false ∧ q.testBit k = false ∧ Runs clip q row

def wipe (r : Nat) := r &&& 509
theorem preserves {x y : Cell} (hr : r < 512) (h : update clip r x y ≠ some R) :
    update clip (wipe r) x y = update clip r x y := by
 have checked : ∀ b : Bool, table (fun k a d => decide
    (update b k a d ≠ some R → update b (wipe k) a d = update b k a d)) := by native_decide
 exact of_decide_eq_true (tab (checked clip) hr x y) h

theorem Tracks.leftPure (hp : 0 < p) (hd : 0 < drift p m)
    (hr : r < 512) (ee : r.testBit 4 = false)
    (run : Runs clip r T.row) : Good clip T.row 1 := by
 cases se : r.testBit 1 with
 | false => exact ⟨r,hr,ee,se,run⟩
 | true =>
   have hf : (p : Int) ≤ drift p m := by
     apply Classical.byContradiction;intro hn
     cases clip with
     | true => exact T.clip hd (by omega) se run
     | false => exact T.full hp hd (by omega) hr ee se run
   have cert : (List.range 512).all (fun k => decide
      (k.testBit 4 = false → wipe k < 512 ∧ (wipe k).testBit 4 = false ∧ (wipe k).testBit 1 = false)) := by
      native_decide
   obtain ⟨h1,h2,h3⟩ := of_decide_eq_true (List.all_eq_true.mp cert _ (List.mem_range.mpr hr)) ee
   refine ⟨wipe r,h1,h2,h3,?_⟩
   intro t j
   rw [preserves hr (by rw [run t j]; exact fun he => T.fast hp hf _ _ (Option.some.inj he)),run t j]
#print axioms Tracks.leftPure
end Strand
