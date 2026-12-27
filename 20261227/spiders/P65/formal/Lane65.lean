import Locate65
import Sweep65
namespace Cooling65.Packing

def side65 (d : Bool) (A : Job) := if d then A.r else A.l
def coord65 (d : Bool) (p : Pos) := if d then p.2 else p.1
def lane65 (d : Bool) (L R : Track) := if d then R else L
def gapId65 (d : Bool) (t : Fin 3) : Fin 6 := ⟨if d then t.val+3 else t.val,by split <;> omega⟩

theorem gapSurj65 (i : Fin 6) : ∃ d t, gapId65 d t=i := by
  by_cases u : i.val<3
  · exact ⟨false,⟨i.val,u⟩,rfl⟩
  exact ⟨true,⟨i.val-3,by omega⟩,Fin.ext (by simp [gapId65];omega)⟩

variable {L R : Track} {r : Nat} (U : Route65 L R r)
def stop65 (j : Nat) := if j<r then U.src j else (L.n,R.n)

theorem gapSide65 (e j : Nat) (d : Bool) (t : Fin 3) :
    (U.item e j).gap (gapId65 d t)=three (lane65 d L R)
      (coord65 d (U.dest j)) (coord65 d (stop65 U j)) t.val := by
  cases d <;> by_cases h : j<r <;>
    simp [Route65.item,stop65,h,splitJob,tailJob,ends,gapId65,lane65,coord65,t.isLt,show ¬t.val+3<3 by omega]

theorem laneStep65 (d : Bool) {j : Nat} (hj : j<r) :
    coord65 d (U.dest j)≤coord65 d (U.src j) ∧
    Block (lane65 d L R) (coord65 d (U.src j)) (coord65 d (U.dest (j+1))) := by
  have s := U.step j hj
  cases d
  · exact ⟨s.1,s.2.2.1⟩
  exact ⟨s.2.1,s.2.2.2⟩

theorem laneBound65 (d : Bool) {j : Nat} (hj : j≤r) :
    coord65 d (U.dest j)≤coord65 d (stop65 U j) ∧
      coord65 d (stop65 U j)≤(lane65 d L R).n := by
  unfold stop65
  split
  · next w =>
    have s := laneStep65 U d w
    exact ⟨s.1,Nat.le_trans (Nat.le_of_lt s.2.1) s.2.2.1⟩
  have p := U.bound hj
  cases d
  · exact ⟨p.1,Nat.le_refl _⟩
  exact ⟨p.2,Nat.le_refl _⟩

theorem rankSeg65 {T : Track} {i j v : Nat} (b : Block T i j) :
    v∈block (seg T i j) ↔ ∃ k, i≤k ∧ k<j ∧ T.rank k=v+1 := by
  have u := b.1
  have := T.positive i (Nat.lt_of_lt_of_le u b.2.1)
  have := b.2.2
  rw [←partRank65 T b,gapPart,ite_eq_left u,blockMem]
  simp only [Seg.stop,seg];omega

theorem indexUnique65 {T : Track} {i j : Nat} (hi : i<T.n) (hj : j<T.n)
    (eq : T.rank i=T.rank j) : i=j := by
  by_cases a : i<j
  · have := T.strict i j a hj;omega
  by_cases b : j<i
  · have := T.strict j i b hi;omega
  omega

theorem chunkInside65 {T : Track} {a z i t : Nat}
    (l : chunkLo65 T a t≤i) (h : i<chunkHi65 T z t) : a≤i ∧ i<z := by
  unfold chunkLo65 at l
  unfold chunkHi65 at h
  (repeat' split at l) <;> (repeat' split at h) <;> omega

#print axioms gapSide65
#print axioms rankSeg65
end Cooling65.Packing
