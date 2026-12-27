import R008Arcs
open Cooling63
namespace Arcs
set_option maxHeartbeats 4000000
variable {W : Type} [DecidableEq W] (H : W → W → Prop) [DecidableRel H]

structure Data (t : Nat) where
  a : W
  b : W
  c : W
  ab : 1 ≤ t → a ≠ b
  far : 2 ≤ t → ¬ H a b
  ac : 3 ≤ t → a ≠ c
  bc : 3 ≤ t → b ≠ c
  far' : 3 ≤ t → ¬ H a c

-- s = 0,1,2,3 is the number of saved spaces.
def site (m s i : Nat) :=
  if s=0 then 2*min m i + (if i>m then 1 else 0)
  else if s=1 then 2*min m i
  else if i≤1 then 0
  else if s=3 ∧ i≥m-1 then 2*m-2
  else 2*min m i-1

variable {m t n s : Nat} {cyc : Bool}
def label (d : Data H t) (m s i : Nat) :=
  if s=3 ∧ i>m then d.c
  else if (s≥2 ∧ i=1) ∨ (s=3 ∧ i=m) ∨ (s≥1 ∧ i>m) then d.b
  else d.a

def Fits (m s : Nat) := s ≤ 3 ∧ (s=2 → 2≤m) ∧ (s=3 → m=1 ∨ 3≤m)

theorem span (hm : m ≥ 1) (ok : Fits m s) (i : Nat) :
    site m s i + s ≤ 2*m+1 := by
  unfold Fits at ok
  unfold site
  grind

theorem across (hm : m ≥ 1) (ok : Fits m s) (i j : Nat) (ij : i < j) (hj : j ≤ m+1)
    (ne : site m s i ≠ site m s j) :
    min j m + site m s i < i + site m s j := by
  unfold Fits at ok
  unfold site at *
  grind

theorem within (hm : m ≥ 1) (ok : Fits m s) (st : s ≤ t) (d : Data H t)
    (i j : Nat) (ij : i < j) (hj : j ≤ m+1) (eq : site m s i = site m s j) :
    min j m < i + (if label H d m s i = label H d m s j then 0
      else if H (label H d m s i) (label H d m s j) then 1 else 2) := by
  have ab := d.ab
  have bc := d.bc
  have ac := d.ac
  have far := d.far
  have far' := d.far'
  unfold Fits at ok
  unfold site at eq
  unfold label
  grind (splits := 18)

theorem attained (hm : m ≥ 1) (ok : Fits m s) (st : s ≤ t) (d : Data H t)
    (size : 2*m+2 ≤ n+s) (wrap : cyc=true → 3*m+2 ≤ n+s) :
    Attains (dist H n cyc) (m+2) := by
  let pos (i : Nat) : Fin n := ⟨site m s i, by have := span hm ok i; omega⟩
  let f (i : Nat) := (pos i, label H d m s i)
  refine ⟨f, ?_⟩
  intro i j ij jm
  rw [show m+2-2=m by omega]
  simp only [f,dist,pos,Fin.mk.injEq]
  split
  · rename_i eq
    exact within H hm ok st d i j ij (by omega) eq
  rename_i ne
  have a := across hm ok i j ij (by omega) ne
  have b := span hm ok j
  unfold gap
  split
  · rename_i h
    specialize wrap h
    omega
  omega

theorem lower (hK : Kind H t) (d : Data H t) (hn : 2 ≤ n) (hc : cyc=true → 3 ≤ n) :
    Attains (dist H n cyc) (result n t cyc) := by
  have tk := hK.small
  let m := result n t cyc - 2
  have info : result n t cyc = m+2 ∧ (m=0 ∨ Fits m (spare m t) ∧ spare m t ≤ t ∧
      2*m+2 ≤ n + spare m t ∧ (cyc=true → 3*m+2 ≤ n + spare m t)) := by
    unfold m Fits spare result
    cases cyc <;> simp only [Bool.false_eq_true, ↓reduceIte] at * <;> grind (splits := 18)
  rw [info.1]
  by_cases small : m=0
  · rw [small]
    let f (i : Nat) : Fin n × W := (⟨if i=0 then 0 else 1, by split <;> omega⟩,d.a)
    refine ⟨f, ?_⟩
    intro i j ij jm
    rw [show i=0 by omega,show j=1 by omega]
    simp [f,dist,gap,Fin.ext_iff]
    split <;> omega
  have a := info.2.resolve_left small
  exact attained H (by omega) a.1 a.2.1 d a.2.2.1 a.2.2.2

#print axioms lower
end Arcs
