import R008Lower

namespace Cooling64.Strip
open Cooling63
variable (p : Params)

def src (j : Nat) := j + min p.s ((j+1)/2)
theorem source (j : Nat) (hj : j<n p-1) :
    src p j < p.m ∧ (j=0 ∨ j+1≤src p j) ∧ (src p j<3*p.s → src p j%3≠1) := by
  have := p.pos
  unfold n at hj
  unfold src
  by_cases e : (j+1)/2 ≤ p.s
  · rw [Nat.min_eq_right e]
    have : j+1 = 2*((j+1)/2) ∨ j+1=2*((j+1)/2)+1 := by omega
    have : j + (j+1)/2 + 1 = 3*((j+1)/2) ∨ j+(j+1)/2=3*((j+1)/2) := by omega
    omega
  rw [Nat.min_eq_left (by omega)]
  omega

theorem separated (i j : Nat) (ij : i<j) (hj : j<n p-1) :
    j < i + Dist p (pt p (src p i)) (pt p (src p j)) := by
  obtain ⟨im,_,ri⟩ := source p i (by omega)
  obtain ⟨jm,_,rj⟩ := source p j hj
  have wide : j+src p i ≤ i+src p j := by unfold src; omega
  have sz := p.size
  have pos := p.pos
  have ne : pt p (src p i) ≠ pt p (src p j) := by
    intro e
    have eq := congrArg (R p) e
    have hi := shapePt p (src p i) (by omega)
    have hk := shapePt p (src p j) (by omega)
    omega
  have := apart p _ _ (by omega) (by omega) ne
  omega

def extra := stem p 1 (by have := p.size; omega)

theorem warm (j : Nat) (hj : j<n p-1) :
    j < Dist p (pt p (src p j)) (extra p) := by
  obtain ⟨jm,lo,mod⟩ := source p j hj
  have h := shapePt p (src p j) (by omega)
  have := p.pos
  unfold n at hj
  unfold extra
  rw [toStem]
  omega

def seq (i : Nat) := if i < n p-1 then pt p (src p (n p-2-i)) else extra p

theorem baseValue : Value (Near (graph p)) (n p) := by
  apply (value_iff (geo p) _).mpr
  refine ⟨upper p,seq p,?_⟩
  intro i j ij hj
  change min j (n p-2) < i + Dist p (seq p i) (seq p j)
  unfold seq
  rw [ite_eq_left (show i<n p-1 by omega)]
  by_cases b : j < n p-1
  · rw [ite_eq_left b,sym]
    have := separated p (n p-2-j) (n p-2-i) (by omega) (by omega)
    omega
  rw [ite_eq_right b]
  have := warm p (n p-2-i) (by omega)
  omega

#print axioms baseValue
end Cooling64.Strip
