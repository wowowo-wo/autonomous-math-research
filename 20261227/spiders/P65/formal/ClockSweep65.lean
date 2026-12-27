import ClockKeys65
namespace Cooling65.Packing.Clock
open Cooling63

variable {S : Spider} {h : Nat} {b : Book S h}

def frameRun (b : Book S h) (n : Nat) (xs : List Nat) (i : Nat) : Meter Bool :=
  match readFrame b n i with
  | none => (false,1)
  | some F =>
    let t := loop (S.arms+1) fun r =>
      dp F.L.track F.R.track b.e (r+1) (n+h+2*S.arms+2) xs
    (t.1,t.2+1)

def framePoly (n : Nat) := loopPoly n (dpPoly (4*n))+1

theorem frameTime (b : Book S h) (hh : h≤size65 S) (i : Nat) :
    (frameRun b (size65 S) (lengths65 b) i).2≤framePoly (size65 S) := by
  have a := sizeArms65 S
  unfold frameRun framePoly
  split
  · exact Nat.succ_le_succ (Nat.zero_le _)
  next F _ =>
    have n : cap65 S h≤4*size65 S := by unfold cap65;omega
    exact Nat.add_le_add_right (loopTime (f:=fun r =>
      dp F.L.track F.R.track b.e (r+1) (cap65 S h) (lengths65 b)) a
      (fun r u => dpTime _ _ _ _ _ _ n (fuelBound65 b (by omega)))) 1

theorem frameEq (b : Book S h) (hh : h≤size65 S) :
    (loop ((size65 S+1)^8) (frameRun b (size65 S) (lengths65 b))).1=true ↔
      ∃ F : Frame b, ∃ r, r≤S.arms ∧ Routed65 F r := by
  rw [loopEq]
  constructor
  · rintro ⟨i,_,z⟩
    unfold frameRun at z
    split at z
    · contradiction
    next F _ =>
      obtain ⟨r,hr,w⟩ := (loopEq _ _).mp z
      rw [dpEq] at w
      exact ⟨F,r,by omega,(checkFrame_iff65 F (by omega)).mp w⟩
  rintro ⟨F,r,hr,w⟩
  obtain ⟨i,u,t⟩ := frameCode F hh
  refine ⟨i,u,?_⟩
  simp only [frameRun,t,loopEq,dpEq]
  exact ⟨r,by omega,(checkFrame_iff65 F hr).mpr w⟩

def bookRun (S : Spider) (h n i : Nat) : Meter Bool :=
  match readBook S h n i with
  | none => (false,1)
  | some b =>
    let p := prepare b
    let t := loop ((n+1)^8) (frameRun b n p.1)
    (t.1,p.2+t.2+1)

def bookPoly (n : Nat) := prepPoly n+loopPoly ((n+1)^8) (framePoly n)+1

theorem bookTime (hh : h≤size65 S) (i : Nat) :
    (bookRun S h (size65 S) i).2≤bookPoly (size65 S) := by
  unfold bookRun bookPoly
  split
  · exact Nat.succ_le_succ (Nat.zero_le _)
  next b _ =>
    simp only [prepareEq]
    exact Nat.add_le_add_right (Nat.add_le_add (prepareTime b)
      (loopTime (Nat.le_refl _) (fun j _ => frameTime b hh j))) 1

def sweep (S : Spider) (n h : Nat) := loop ((n+1)^4) (bookRun S h n)
def sweepPoly (n : Nat) := loopPoly ((n+1)^4) (bookPoly n)

theorem sweepTime (hh : h≤size65 S) :
    (sweep S (size65 S) h).2≤sweepPoly (size65 S) :=
  loopTime (Nat.le_refl _) (fun i _ => bookTime hh i)

theorem sweepEq (hh : h≤size65 S) :
    (sweep S (size65 S) h).1=sweep65 S h := by
  apply Bool.eq_iff_iff.mpr
  rw [sweep,loopEq,sweep_iff65]
  constructor
  · rintro ⟨i,_,v⟩
    unfold bookRun at v
    split at v
    · contradiction
    next b _ =>
      simp only [prepareEq] at v
      exact ⟨b,(frameEq b hh).mp v⟩
  rintro ⟨b,t⟩
  obtain ⟨i,u,v⟩ := bookCode b hh
  refine ⟨i,u,?_⟩
  simp only [bookRun,v,prepareEq]
  exact (frameEq b hh).mpr t

#print axioms sweepEq
#print axioms sweepTime
end Cooling65.Packing.Clock
