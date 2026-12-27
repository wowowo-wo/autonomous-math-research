import ClockSweep65
namespace Cooling65.Packing.Clock
open Cooling63

variable {S : Spider}

theorem tiny {q : Nat} (u : q≤2) (n : q≤size65 S) :
    ∃ f, Plays (Near S) q f := by
  by_cases t : q≤1
  · refine ⟨fun _ => center S,(plays_iff (metric S) _ _).mpr ?_⟩
    intro i j ij jq;omega
  have arms : 1≤S.arms := by
    by_cases e : S.arms=0
    · simp [size65,sum,e] at n;omega
    omega
  let v : Point S := ⟨(1,1),arms,Or.inr ⟨Nat.zero_lt_succ _,Nat.zero_lt_succ _,S.pos 1 (by decide) arms⟩⟩
  refine ⟨fun i => if i=0 then center S else v,(plays_iff (metric S) _ _).mpr ?_⟩
  intro i j ij jq
  rw [show i=0 by omega,show j=1 by omega,show q=2 by omega]
  change 0<0+1
  decide

def decision (S : Spider) (n q : Nat) : Meter Bool :=
  if n<q then (false,1) else if q≤2 then (true,1) else
    let z := sweep S n (q-2)
    (z.1,z.2+1)

theorem decisionEq (S : Spider) (q : Nat) :
    (decision S (size65 S) q).1=decide65 S q := by
  unfold decision decide65
  by_cases a : size65 S<q
  · simp [a]
  by_cases t : q≤2
  · simp [a,t,(run_iff S q).mpr (tiny t (by omega))]
  simp [a,t,sweepEq (S:=S) (h:=q-2) (by omega)]

theorem decisionTime (S : Spider) (q : Nat) :
    (decision S (size65 S) q).2≤sweepPoly (size65 S)+1 := by
  unfold decision
  split
  · exact Nat.succ_le_succ (Nat.zero_le _)
  split
  · exact Nat.succ_le_succ (Nat.zero_le _)
  exact Nat.add_le_add_right (sweepTime (by omega)) 1

def rounds (S : Spider) (n : Nat) : Nat → Meter Nat
  | 0 => (0,1)
  | k+1 =>
    let t := decision S n (k+1)
    if t.1 then (k+1,t.2+1) else
      let prev := rounds S n k
      (prev.1,t.2+prev.2+1)

theorem roundsEq (S : Spider) (k : Nat) :
    (rounds S (size65 S) k).1=maxRounds65 S k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rounds,maxRounds65,decisionEq]
    split <;> simp [ih]

theorem roundsTime (S : Spider) (k : Nat) :
    (rounds S (size65 S) k).2≤k*(sweepPoly (size65 S)+2)+1 := by
  induction k with
  | zero => simp [rounds]
  | succ k ih =>
    have := decisionTime S (k+1)
    rw [rounds,Nat.succ_mul]
    split <;> simp only <;> omega

#print axioms roundsEq
#print axioms roundsTime
end Cooling65.Packing.Clock
