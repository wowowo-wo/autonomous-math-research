import R012Purity
namespace Strand
open Cell
variable {p n r : Nat} {m : Int} {clip : Bool} (T : Tracks n p m)

theorem flip2 (x : Cell) : flip (flip x) = x := by cases x <;> rfl
theorem flipHold {x a : Cell} (h : holds x a) : holds (flip x) (flip a) := by
 cases x <;> cases a <;> first | contradiction | rfl
theorem flipEntry {x a : Cell} (h : holds x a) : entry (flip a) = 1 - entry a := by
 obtain ⟨he,hc,_⟩ := occ_valid _ _ h
 cases a <;> first | contradiction | decide
theorem flipOut {x a : Cell} (h : holds x a) : out (flip a) = 1 - out a := by
 obtain ⟨he,hc,_⟩ := occ_valid _ _ h
 cases a <;> first | contradiction | decide

def reflect (f : Nat → Int → Cell) (t : Nat) (j : Int) := flip (f t (-j-t))
theorem reflect2 (f : Nat → Int → Cell) : reflect (reflect f) = f := by
 funext t j; unfold reflect;rw [flip2,show -(-j-↑t)-↑t=j by omega]

def Tracks.rev : Tracks n p (↑p - m) where
 row := reflect T.row
 j := fun i t => -T.j (n-i) t - t
 a := fun i t => flip (T.a (n-i) t)
 atSlot := by
   intro i hi t;unfold reflect
   rw [show -(-T.j (n-i) t - ↑t)-↑t=T.j (n-i) t by omega]
   exact flipHold (T.atSlot _ (by omega) _)
 cover := by
   intro t z b h
   obtain ⟨i,hi,hj,hb⟩ := T.cover _ _ _ (by simpa only [reflect,flip2] using flipHold h :
     holds (T.row t (-z-↑t)) (flip b))
   refine ⟨n-i,by omega,?_⟩
   rw [show n-(n-i)=i by omega,hb,flip2];exact ⟨by omega,rfl⟩
 sorted := by
   intro i k hik hk t
   rw [flipEntry (T.atSlot (n-i) (by omega) t),flipEntry (T.atSlot (n-k) (by omega) t)]
   have := T.sorted (n-k) (n-i) (by omega) (by omega) t
   omega
 follow := by
   intro i hi t
   rw [flipOut (T.atSlot (n-i) (by omega) t),flipEntry (T.atSlot (n-i) (by omega) (t+1))]
   have := T.follow (n-i) (by omega) t
   omega
 cycle := by
   intro i hi t
   obtain ⟨h,e⟩ := T.cycle (n-i) (by omega) t
   rw [e];exact ⟨by omega,rfl⟩
 translate := by
   intro t z;unfold reflect
   rw [show -(z-(↑p-m))-↑(t+p) = (-z-↑t)-m by omega,T.translate]

theorem reflectRuns {f : Nat → Int → Cell} (hr : r < 512) (run : Runs clip r f) :
    Runs clip (mirror r) (reflect f) := by
 have checked : ∀ b : Bool, table (fun k x y =>
   decide (update b (mirror k) (flip y) (flip x) = (update b k x y).map flip)) := by native_decide
 intro t z
 unfold reflect
 rw [of_decide_eq_true (tab (checked clip) hr (f t (-(z+1)-↑t)) (f t (-z-↑t))),
     show -z-↑t=-(z+1)-↑t+1 by omega,run t,show -(z+1)-↑t= -z-↑(t+1) by omega]
 rfl

theorem mirrorBits (hr : r < 512) (ee : r.testBit 4 = false) :
    mirror r < 512 ∧ (mirror r).testBit 4 = false ∧ (mirror r).testBit 3 = r.testBit 1 := by
 have h : (List.range 512).all fun k => decide (k.testBit 4 = false →
    mirror k < 512 ∧ (mirror k).testBit 4 = false ∧ (mirror k).testBit 3 = k.testBit 1) := by
    native_decide
 exact of_decide_eq_true (List.all_eq_true.mp h _ (List.mem_range.mpr hr)) ee

theorem Tracks.rightPure (hp : 0 < p) (hd : drift p m < 0)
    (hr : r < 512) (ee : r.testBit 4 = false)
    (run : Runs clip r T.row) : Good clip T.row 3 := by
 obtain ⟨mr,me,_⟩ := mirrorBits hr ee
 have neg : 0 < drift p (↑p-m) := by unfold drift at *;omega
 obtain ⟨k,hk,ke,ks,kr⟩ := T.rev.leftPure hp neg mr me (reflectRuns hr run)
 obtain ⟨lb,le,ls⟩ := mirrorBits hk ke
 refine ⟨mirror k,lb,le,ls.trans ks,?_⟩
 have h : Runs clip (mirror k) (reflect (reflect T.row)) := reflectRuns hk kr
 rwa [reflect2] at h

/-- Every nonzero-drift finite noncrossing periodic strand diagram has
    a rule generating the entire same diagram with the purity bit cleared. -/
theorem pureGlider (hp : 0 < p) (hd : drift p m ≠ 0)
    (hr : r < 512) (ee : r.testBit 4 = false)
    (run : Runs clip r T.row) :
    Good clip T.row (if 0 < drift p m then 1 else 3) := by
 split
 · exact T.leftPure hp (by omega) hr ee run
 · exact T.rightPure hp (by omega) hr ee run
#print axioms pureGlider
end Strand
