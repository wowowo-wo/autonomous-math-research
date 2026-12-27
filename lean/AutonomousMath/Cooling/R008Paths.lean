import R008Build
open Cooling63
namespace Arcs
set_option maxHeartbeats 2000000
variable {W : Type} [DecidableEq W] (H : W → W → Prop) [DecidableRel H]
variable {n t : Nat} {cyc : Bool}

def len (cyc : Bool) (x y : Fin n) :=
  if cyc then min (gap x.val y.val) (n-gap x.val y.val)
  else gap x.val y.val

def adjacent (cyc : Bool) (x y : Fin n) :=
  gap x.val y.val = 1 ∨ (cyc = true ∧ gap x.val y.val+1=n)

theorem nearer (hn : 2 ≤ n) (x y : Fin n) (xy : x ≠ y) (k : Nat)
    (h : len cyc x y ≤ k+1) :
    ∃ z, len cyc x z ≤ k ∧ adjacent cyc z y := by
  have hx := x.isLt
  have hy := y.isLt
  have ne : x.val ≠ y.val := mt Fin.ext xy
  unfold len gap at h
  by_cases a : gap x.val y.val ≤ k+1
  · unfold gap at a
    by_cases b : x.val < y.val
    · refine ⟨⟨y.val-1,by omega⟩,?_,Or.inl ?_⟩
      · simp only [len,gap]; split <;> omega
      · simp only [gap]; omega
    refine ⟨⟨y.val+1,by omega⟩,?_,Or.inl ?_⟩
    · simp only [len,gap]; split <;> omega
    · simp only [gap]; omega
  unfold gap at a
  split at h
  · rename_i cycle
    by_cases b : x.val < y.val
    · by_cases c : y.val+1=n
      · refine ⟨⟨0,by omega⟩,?_,Or.inr ⟨cycle,?_⟩⟩
        · simp only [len,gap,cycle,↓reduceIte]; omega
        · simp only [gap]; omega
      refine ⟨⟨y.val+1,by omega⟩,?_,Or.inl ?_⟩
      · simp only [len,gap,cycle,↓reduceIte]; omega
      · simp only [gap]; omega
    by_cases c : y.val=0
    · refine ⟨⟨n-1,by omega⟩,?_,Or.inr ⟨cycle,?_⟩⟩
      · simp only [len,gap,cycle,↓reduceIte]; omega
      · simp only [gap]; omega
    refine ⟨⟨y.val-1,by omega⟩,?_,Or.inl ?_⟩
    · simp only [len,gap,cycle,↓reduceIte]; omega
    · simp only [gap]; omega
  · omega

theorem oneStep (x y z : Fin n) (k : Nat) (h : len cyc x z ≤ k)
    (a : adjacent cyc z y) : len cyc x y ≤ k+1 := by
  unfold adjacent gap at a
  unfold len gap at *
  have := x.isLt
  have := y.isLt
  have := z.isLt
  cases cyc <;> simp only [Bool.false_eq_true,↓reduceIte] at * <;> grind

def edge (cyc : Bool) (u v : Fin n × W) :=
  adjacent cyc u.1 v.1 ∨ u.1 = v.1 ∧ (u.2 = v.2 ∨ H u.2 v.2)

theorem formula (u v : Fin n × W) (k : Nat) :
    dist H n cyc u v ≤ k ↔ len cyc u.1 v.1 ≤ k ∧
    (u.1 = v.1 → 2 ≤ k ∨ (1 ≤ k ∧ H u.2 v.2) ∨ u.2 = v.2) := by
  by_cases eq : u.1 = v.1
  · unfold dist len gap
    rw [ite_eq_left eq,eq]
    grind
  simp [dist,len,eq]

theorem realDistance (hn : 2 ≤ n) :
    MetricOf (edge (n:=n) H cyc) (dist H n cyc) := by
  have zero (x y : Fin n × W) : dist H n cyc x y = 0 ↔ y=x := by
    rw [← Nat.le_zero, formula]
    have hx := x.1.isLt
    have hy := y.1.isLt
    constructor
    · rintro ⟨a,b⟩
      unfold len gap at a
      have e : y.1 = x.1 := Fin.ext (by split at a <;> omega)
      exact Prod.ext e (by have := b e.symm; simp at this; exact this.symm)
    · rintro rfl
      simp [len,gap]
  refine ⟨zero,?_⟩
  intro x y k
  rw [formula]
  constructor
  · rintro ⟨a,b⟩
    by_cases eq : x.1=y.1
    · rcases b eq with two | ⟨_,h⟩ | h
      · have nb : ∃ z : Fin n, gap z.val x.1.val = 1 := by
          by_cases p : x.1.val = 0
          · exact ⟨⟨1,by omega⟩,by simp [gap,p]⟩
          exact ⟨⟨x.1.val-1,by omega⟩,by simp only [gap]; omega⟩
        obtain ⟨z,hz⟩ := nb
        refine ⟨(z,x.2), (formula H _ _ _).mpr ⟨?_,fun _ => Or.inr (Or.inr rfl)⟩, Or.inl (Or.inl ?_)⟩
        · unfold gap at hz
          simp only [len,gap]; split <;> omega
        · rw [← eq]; exact hz
      · exact ⟨x, by simp [dist], Or.inr ⟨eq,Or.inr h⟩⟩
      · exact ⟨x, by simp [dist], Or.inr ⟨eq,Or.inl h⟩⟩
    obtain ⟨z,hz,zy⟩ := nearer hn _ _ eq k a
    exact ⟨(z,x.2),(formula H _ _ _).mpr ⟨hz, fun _ => Or.inr (Or.inr rfl)⟩, Or.inl zy⟩
  · rintro ⟨z,dxz,zy⟩
    have u := ((formula H x z k).mp dxz).1
    constructor
    · rcases zy with a | ⟨a,_⟩
      · exact oneStep _ _ _ _ u a
      · rw [← a]; omega
    intro eq
    by_cases two : 2 ≤ k+1
    · exact Or.inl two
    have ez := (zero x z).mp (by omega)
    subst z
    rcases zy with a | ⟨_,b | b⟩
    · unfold adjacent gap at a
      rw [eq] at a
      omega
    · exact Or.inr (Or.inr b)
    · exact Or.inr (Or.inl ⟨by omega,b⟩)

theorem exactCooling (hK : Kind H t) (d : Data H t) (hn : 2 ≤ n) (hc : cyc=true → 3 ≤ n) :
    AtMost (edge (n:=n) H cyc) (result n t cyc) ∧
      ∃ f, Plays (edge (n:=n) H cyc) (result n t cyc) f := by
  have geo := realDistance (cyc:=cyc) H hn
  obtain ⟨f,hf⟩ := lower H hK d hn hc
  exact ⟨(upper_iff geo _).mpr (upper H hK hn hc),f,(plays_iff geo _ _).mpr hf⟩
#print axioms exactCooling

def multiple {W : Type} := ∃ a b : W, a ≠ b
def missing := ∃ a b : W, a ≠ b ∧ ¬ H a b
def branching := ∃ a b c : W, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ¬ H a b ∧ ¬ H a c

open Classical in
noncomputable def category :=
  if branching H then 3 else if missing H then 2 else if multiple (W:=W) then 1 else 0

omit [DecidableEq W] [DecidableRel H] in
theorem classify [Nonempty W] : Kind H (category H) ∧ Nonempty (Data H (category H)) := by
  classical
  let z := Classical.choice (inferInstance : Nonempty W)
  constructor
  · constructor
    · unfold category; grind
    · intro a b h
      have u : multiple (W:=W) := ⟨a,b,h⟩
      unfold category; grind
    · intro a b h g
      have u : missing H := ⟨a,b,h,g⟩
      unfold category; grind
    · intro a b c u v w s t
      simp [category,show branching H from ⟨a,b,c,u,v,w,s,t⟩]
  unfold category
  split
  · rename_i br
    obtain ⟨a,b,c,u,v,w,s,t⟩ := br
    exact ⟨⟨a,b,c,fun _ => u,fun _ => s,fun _ => v,fun _ => w,fun _ => t⟩⟩
  split
  · rename_i miss
    obtain ⟨a,b,u,v⟩ := miss
    exact ⟨⟨a,b,z,fun _ => u,fun _ => v,by omega,by omega,by omega⟩⟩
  split
  · rename_i mult
    obtain ⟨a,b,u⟩ := mult
    exact ⟨⟨a,b,z,fun _ => u,by omega,by omega,by omega,by omega⟩⟩
  exact ⟨⟨z,z,z,by omega,by omega,by omega,by omega,by omega⟩⟩

theorem classification [Nonempty W] (hn : 2 ≤ n) (hc : cyc=true → 3 ≤ n) :
    AtMost (edge (n:=n) H cyc) (result n (category H) cyc) ∧
      ∃ f, Plays (edge (n:=n) H cyc) (result n (category H) cyc) f := by
  obtain ⟨kind,⟨d⟩⟩ := classify H
  exact exactCooling H kind d hn hc
#print axioms classification
end Arcs
