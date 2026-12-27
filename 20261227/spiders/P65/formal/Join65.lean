import Merge65
namespace Cooling65.Packing

variable {S : Spider} {h : Nat} {b : Book S h} (F : Frame b)

def span65 (b : Book S h) (d : Bool) := if d then b.problem.right else b.problem.left

theorem freeComplement65 (d : Bool) (v : Nat) :
    (∃ k, k<(lane65 d F.L.track F.R.track).n ∧ (lane65 d F.L.track F.R.track).rank k=v+1) ↔
    v<span65 b d ∧ v∉block (side65 d F.a) ∧ v∉block (side65 d F.d) := by
  rw [←laneEq65,(laneH65 F d).exactRanks]
  have ex (H : Holes) : H.free v ↔ v<H.n ∧ Apart ⟨v,1⟩ H.a ∧ Apart ⟨v,1⟩ H.b := by
    unfold Holes.free Apart Seg.stop
    simp only;omega
  have one (s : Seg) : Apart ⟨v,1⟩ s ↔ v∉block s := by
    rw [blockMem]
    unfold Apart Seg.stop
    simp only;omega
  rw [ex,←one,←one]
  cases d
  · simp only [laneH65,side65,span65,Bool.false_eq_true,ite_false]
    rw [F.leftSpec.1,F.leftSpec.2.2]
  simp only [laneH65,side65,span65,ite_true]
  rw [F.rightSpec.1,F.rightSpec.2.2]

def join65 (J : Plan) (i : Nat) :=
  if i=b.x then F.a else if i=secondId b then F.d else J i

theorem otherSide65 {i : Nat} (m : i∈b.problem.ids) :
    i∈others65 b ↔ i≠b.x ∧ i≠secondId b := by
  have := (bookId b _).mp m
  rw [otherMem65]
  unfold secondId; split <;> constructor <;> intro u
  · exact ⟨Ne.symm u.2.1,by omega⟩
  · exact ⟨m,Ne.symm u.1,by omega⟩
  · exact ⟨Ne.symm u.2.1,Ne.symm u.2.2⟩
  exact ⟨m,Ne.symm u.1,Ne.symm u.2⟩

theorem joinOther65 {i : Nat} (m : i∈others65 b) (J : Plan) : join65 F J i=J i := by
  have n := (otherSide65 ((otherMem65 b i).mp m).1).mp m
  simp [join65,n.1,n.2]

theorem slotUsed65 {i : Nat} {A : Job} (ok : SlotOK b i A) (bd : i≤S.arms)
    {d : Bool} {v : Nat} (w : v∈block (side65 d A)) :
    i∈b.problem.ids ∧ v<span65 b d := by
  obtain ⟨⟨l,r⟩,t⟩ := ok
  have z := (blockMem.mp w).2
  have pos : 0<i := by
    by_cases u : i=0
    · rw [ite_eq_left u] at t
      have := (blockMem.mp w).1
      cases d <;> simp [side65,Seg.stop] at this z <;> omega
    omega
  refine ⟨(bookId b i).mpr ⟨pos,bd⟩,?_⟩
  cases d
  · exact Nat.lt_of_lt_of_le z l
  exact Nat.lt_of_lt_of_le z r

variable {J : Plan}

theorem joinFit65 (p : FreePlan65 F.L.track F.R.track (others65 b) S.len b.e J)
    {i : Nat} (m : i∈b.problem.ids) : b.problem.cost i (join65 F J i) ≤ S.len i := by
  have pos := (bookId b i).mp m
  unfold join65
  split
  · next e =>
    subst i
    have t := F.ok.1.2
    rw [ite_eq_right (by omega)] at t
    exact t
  next x =>
    split
    · next e =>
      subst i
      have t := F.ok.2.1.2
      rw [ite_eq_right (by omega)] at t
      exact t
    next y =>
      have u := (otherSide65 m).mpr ⟨x,y⟩
      obtain ⟨_,l,r⟩ := (otherMem65 b _).mp u
      rw [ordinary b l r]
      exact p.1 i u

theorem joinCover65 (p : FreePlan65 F.L.track F.R.track (others65 b) S.len b.e J)
    (d : Bool) (v : Nat) : v<span65 b d ↔
    ∃ i∈b.problem.ids, v∈block (side65 d (join65 F J i)) := by
  have by2 : secondId b≤S.arms := by have := b.by';unfold secondId;split <;> omega
  have ex := (freeComplement65 F d v).symm.trans (p.2.2 d v)
  constructor
  · intro lt
    by_cases a : v∈block (side65 d F.a)
    · exact ⟨b.x,(slotUsed65 F.ok.1 b.bx a).1,by simpa [join65] using a⟩
    by_cases c : v∈block (side65 d F.d)
    · have m := (slotUsed65 F.ok.2.1 by2 c).1
      have := (bookId b _).mp m
      have ne : secondId b≠b.x := by by_cases e : b.y=b.x <;> simp [secondId,e] at this ⊢
      exact ⟨_,m,by simpa [join65,ne] using c⟩
    obtain ⟨i,m,u⟩ := ex.mp ⟨lt,a,c⟩
    exact ⟨i,((otherMem65 b _).mp m).1,by rw [joinOther65 F m];exact u⟩
  rintro ⟨i,m,w⟩
  unfold join65 at w
  split at w
  · exact (slotUsed65 F.ok.1 b.bx w).2
  next a =>
    split at w
    · exact (slotUsed65 F.ok.2.1 by2 w).2
    next c => exact (ex.mpr ⟨i,(otherSide65 m).mpr ⟨a,c⟩,w⟩).1

#print axioms joinCover65
#print axioms joinFit65
end Cooling65.Packing
