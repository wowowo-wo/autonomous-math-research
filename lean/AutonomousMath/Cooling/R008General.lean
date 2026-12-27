import R008Dynamics
open Cooling63
namespace Cooling64
variable {V W : Type} (G : Space V)

theorem advance {m k : Nat} {f : Nat → V} (h : Relax G m k f)
    (s : f k ≠ f (k+1)) : Relax G m (k+1) f := by
  intro i j ij jm
  rcases h i j ij jm with l|⟨ki,e,eq⟩
  · exact Or.inl l
  have : i ≠ k := by rintro rfl; subst j; exact s eq
  exact Or.inr ⟨by omega,e,eq⟩

theorem squeeze {m k : Nat} {f : Nat → V} (h : Relax G m k f)
    (room : k+4 ≤ m) :
    ∃ g, Relax G (m-1) (k+2) g ∧ ∀ i, k+2 ≤ i → g i = f (i+1) := by
  obtain ⟨x,px,_⟩ := leftWave (r:=k+3) G h (by omega) (by omega)
  let g := fun i => if i ≤ k then f i else if i=k+1 then x else f (i+1)
  have suffixEq (i) (hi : k+2 ≤ i) : g i = f (i+1) := by
    simp [g,show ¬i≤k by omega,show i≠k+1 by omega]
  have prefixEq (i) (hi : i ≤ k) : g i = f i := by simp [g,hi]
  have mid : g (k+1) = x := by simp [g]; omega
  refine ⟨g,?_,suffixEq⟩
  intro i j ij jm
  by_cases jk : j ≤ k
  · rw [prefixEq i (by omega),prefixEq j jk]
    rcases h i j ij (by omega) with a|⟨b,_⟩ <;> omega
  by_cases jx : j=k+1
  · subst j
    rw [mid,prefixEq i (by omega)]
    exact Or.inl (px.1 i (by omega))
  rw [suffixEq j (by omega)]
  by_cases ik : i ≤ k
  · rw [prefixEq i ik]
    rcases h i (j+1) (by omega) (by omega) with a|⟨_,b,_⟩ <;> omega
  by_cases ix : i=k+1
  · subst i; rw [mid]
    have := px.2 (j+1) (by omega) (by omega)
    omega
  rw [suffixEq i (by omega)]
  rcases h (i+1) (j+1) (by omega) (by omega) with a|⟨_,b,c⟩
  · omega
  · exact Or.inr ⟨by omega,by omega,c⟩

theorem score {n m k : Nat} {f : Nat → V} (up : Upper G.d n)
    (h : Relax G m k f) (hk : k < m) :
    2*m+k+1 ≤ 3*n ∧
    (k+4 ≤ m → f (m-4) ≠ f (m-3) → 2*m+k+2 ≤ 3*n) := by
  by_cases room : k+4 ≤ m
  · obtain ⟨g,hg,suf⟩ := squeeze G h room
    have ih := score up hg (by omega)
    refine ⟨by omega,?_⟩
    intro _ ne
    by_cases four : m = k+4
    · have s : f k ≠ f (k+1) := by
        rwa [show m-4=k by omega, show m-3=k+1 by omega] at ne
      obtain ⟨z,hz⟩ := tail G (advance G h s) (by omega)
      have := up m z hz
      omega
    by_cases many : k+7 ≤ m
    · have v := ih.2 (by omega) (by
        rw [suf _ (by omega),suf _ (by omega),
          show m-1-4+1=m-4 by omega,show m-1-3+1=m-3 by omega]
        exact ne)
      omega
    obtain ⟨z,hz⟩ := tail G hg (by omega)
    have := up _ _ hz
    omega
  obtain ⟨z,hz⟩ := tail G h (by omega)
  have := up _ _ hz
  omega
termination_by m

theorem backward {m : Nat} {f : Nat → V} (h : Relax G m 0 f) :
    Relax G m 0 (fun i => f (m-1-i)) := by
  intro i j ij jm
  rcases h (m-1-j) (m-1-i) (by omega) (by omega) with a|⟨_,b,c⟩
  · left
    rw [G.sym] at a
    dsimp
    omega
  · exact Or.inr ⟨by omega,by omega,c.symm⟩

theorem general {n m : Nat} {f : Nat → V} (up : Upper G.d n)
    (hn : 2 ≤ n) (h : Relax G m 0 f) :
    m+1 ≤ 3*n/2 + (if n=3 then 1 else 0) := by
  by_cases short : m ≤ 4
  · by_cases zero : m = 0
    · omega
    have := (score G up h (by omega)).1
    split <;> omega
  suffices 2*m+2 ≤ 3*n by omega
  by_cases first : f 0 ≠ f 1
  · have := (score G up (advance G h first) (by omega)).1
    omega
  by_cases middle : f 2 ≠ f 3
  · have := (score G up (backward G h) (by omega)).2 (by omega) (by
      rw [show m-1-(m-4)=3 by omega,show m-1-(m-3)=2 by omega]
      exact Ne.symm middle)
    omega
  obtain ⟨g,hg,suf⟩ := squeeze G h (by omega)
  have s : g (0+2) ≠ g (0+2+1) := by
    rw [suf _ (by omega),suf _ (by omega)]
    intro eq
    have same : f 2 = f 4 := (Classical.byContradiction middle).trans eq
    have z : G.d (f 2) (f 4) = 0 := by rw [same,G.self]
    rcases h 2 4 (by omega) (by omega) with a|⟨_,b,_⟩ <;> omega
  have := (score G up (advance G hg s) (by omega)).1
  omega

variable [DecidableEq V] [DecidableEq W] (H : W → W → Prop) [DecidableRel H]

theorem metric_product (n : Nat) (hn : 2 ≤ n) (up : Upper G.d n) :
    Upper (lex G H) (3*n/2 + (if n=3 then 1 else 0)) := by
  intro q f h
  have wf : Relax G (q-1) 0 (fun i => (f i).1) := by
    intro i j ij jm
    have ht := h i j ij (by omega)
    unfold lex at ht
    split at ht
    · rename_i same
      right
      refine ⟨by omega, ?_, same⟩
      split at ht
      · omega
      split at ht <;> omega
    · left
      dsimp
      omega
  have := general G up hn wf
  omega

theorem cooling_product (geo : Shortest G) (n : Nat) (hn : 2 ≤ n) (up : AtMost (Near G) n) :
    AtMost (ProductNear G H) (3*n/2 + (if n=3 then 1 else 0)) :=
  (upper_iff (productMetric G H geo) _).mpr (metric_product G H n hn ((upper_iff geo _).mp up))

#print axioms cooling_product
end Cooling64
