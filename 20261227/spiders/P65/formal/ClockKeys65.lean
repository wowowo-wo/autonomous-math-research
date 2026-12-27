import ClockTable65
namespace Cooling65.Packing.Clock

variable {S : Spider} {h : Nat} {b : Book S h}

def readBook (S : Spider) (h n i : Nat) :=
  decodeBook S h (digit n 0 i,digit n 1 i,digit n 2 i,digit n 3 i)

theorem bookCode (b : Book S h) (hh : h≤size65 S) :
    ∃ i, i<(size65 S+1)^4 ∧ readBook S h (size65 S) i=some b := by
  let n := size65 S
  have d := sizeArms65 S
  have := b.cut
  have := b.bit
  have := b.bx
  have := b.by'
  let w : Word n 4 := fun k =>
    if k.val=0 then ⟨b.c,by omega⟩ else if k.val=1 then ⟨b.e,by omega⟩
    else if k.val=2 then ⟨b.x,by omega⟩ else ⟨b.y,by omega⟩
  refine ⟨_,encBound n 4 w,?_⟩
  unfold readBook
  rw [digit_encode _ _ _ _ (by decide),digit_encode _ _ _ _ (by decide),
      digit_encode _ _ _ _ (by decide),digit_encode _ _ _ _ (by decide)]
  change decodeBook S h (b.c,b.e,b.x,b.y)=some b
  simp only [decodeBook]
  rw [dite_eq_left ⟨b.bit,b.cut,b.span,b.bx,b.by',b.special,b.distinct⟩]

def readFrame (b : Book S h) (n i : Nat) : Option (Frame b) :=
  let a : Job := ⟨⟨digit n 0 i,digit n 1 i⟩,⟨digit n 2 i,digit n 3 i⟩⟩
  let d : Job := ⟨⟨digit n 4 i,digit n 5 i⟩,⟨digit n 6 i,digit n 7 i⟩⟩
  if p : Allowed b a d then some ⟨a,d,p⟩ else none

theorem frameCode (F : Frame b) (hh : h≤size65 S) :
    ∃ i, i<(size65 S+1)^8 ∧ readFrame b (size65 S) i=some F := by
  let n := size65 S
  have l : b.problem.left≤h := b.span
  have r : b.problem.right≤h := Nat.sub_le _ _
  have u := F.ok.1.1
  have v := F.ok.2.1.1
  unfold Limit Seg.stop at u v
  let w : Word n 8 := fun k =>
    if k.val=0 then ⟨F.a.l.x,by omega⟩ else if k.val=1 then ⟨F.a.l.w,by omega⟩
    else if k.val=2 then ⟨F.a.r.x,by omega⟩ else if k.val=3 then ⟨F.a.r.w,by omega⟩
    else if k.val=4 then ⟨F.d.l.x,by omega⟩ else if k.val=5 then ⟨F.d.l.w,by omega⟩
    else if k.val=6 then ⟨F.d.r.x,by omega⟩ else ⟨F.d.r.w,by omega⟩
  refine ⟨_,encBound n 8 w,?_⟩
  simp only [readFrame]
  repeat' rw [digit_encode _ _ _ _ (by decide)]
  change (if p : Allowed b F.a F.d then some (Frame.mk F.a F.d p) else none)=some F
  rw [dite_eq_left F.ok]

def loop (m : Nat) (f : Nat → Meter Bool) : Meter Bool :=
  let v := test f (List.range m)
  (v.1,m+1+v.2)

def loopPoly (m k : Nat) := m+1+(m*(k+1)+1)

theorem loopEq (m : Nat) (f : Nat → Meter Bool) :
    (loop m f).1=true ↔ ∃ i, i<m ∧ (f i).1=true := by
  simp [loop,testEq,List.any_eq_true]

theorem loopTime {m k limit : Nat} {f : Nat → Meter Bool}
    (u : m≤limit) (cost : ∀ i, i<m → (f i).2≤k) : (loop m f).2≤loopPoly limit k := by
  unfold loopPoly
  apply Nat.add_le_add (Nat.add_le_add_right u 1)
  apply Nat.le_trans (testTime f _ k (fun i h => cost i (List.mem_range.mp h)))
  rw [List.length_range]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ u) 1

#print axioms bookCode
#print axioms frameCode
end Cooling65.Packing.Clock
