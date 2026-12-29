import ShiftGraphs.Linear

/-! # Prescribing the first scale with no bounded palette -/
namespace ShiftGraphs
namespace Levels

variable {L N n r C q : ℕ}

abbrev Symbol (L N : ℕ) := Fin L × Fin N

def step (x y : Symbol L N) : Prop :=
  y.1.val = (x.1.val+1)%L

theorem serial (hL : 1 ≤ L) : Serial (step (N:=N) (L:=L)) := by
  intro x
  constructor
  · let k := if x.1.val = 0 then L-1 else x.1.val-1
    have h : k < L := by dsimp [k]; split <;> omega
    refine ⟨(⟨k,h⟩,x.2), ?_⟩
    change x.1.val = (k+1)%L
    dsimp only [k]
    split
    · rwa [Nat.sub_add_cancel hL,Nat.mod_self]
    · rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt x.1.isLt]
  · exact ⟨(⟨_, Nat.mod_lt (x.1.val+1) hL⟩,x.2),rfl⟩

theorem start_phase (hr : 1 ≤ r) (hl : r < L) :
    Proper (step (N:=N) (L:=L)) r L := by
  refine ⟨Prod.fst, ?_⟩
  rintro _ _ ⟨x,h,rfl,rfl⟩ e
  have all (i : ℕ) (hi : i ≤ r) : (x i).1.val = ((x 0).1.val+i)%L := by
    induction i with
    | zero => exact (Nat.mod_eq_of_lt (x 0).1.isLt).symm
    | succ i ih =>
      rw [show (x (i+1)).1.val = ((x i).1.val+1)%L from h i (by omega),
          ih (by omega), Nat.mod_add_mod, Nat.add_assoc]
  have t := all _ le_rfl
  rw [← e] at t
  let a := (x 0).1.val
  have ha : a < L := (x 0).1.isLt
  change a = (a+r)%L at t
  by_cases lt : a+r < L
  · rw [Nat.mod_eq_of_lt lt] at t
    omega
  · rw [show a+r = a+r-L+L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at t
    omega

theorem clique (hL : 1 ≤ L) (h : Proper (step (L:=L) (N:=N)) L q) : N ≤ q := by
  obtain ⟨c,hc⟩ := h
  let v (i : Fin N) : Symbol L N := (⟨0,hL⟩,i)
  have inj : Function.Injective (c ∘ v) := by
    intro i j e
    let x (t : ℕ) : Symbol L N := (⟨t%L, Nat.mod_lt _ hL⟩, if t=0 then i else j)
    have a : Valid step (L+1) x := by
      intro t _
      exact (Nat.mod_add_mod t L 1).symm
    have p : x 0 = v i := by simp [x,v]
    have q' : x L = v j := by simp [x,v,show L ≠ 0 by omega]
    exact congrArg Prod.snd (hc _ _ ⟨x,a,p,q'⟩ e)
  simpa using Fintype.card_le_of_injective _ inj

theorem fails (hL : 1 ≤ L) (hn : 20*(L+1)*(C+L) < n)
    (big : logstar q+10*L+20 < n) :
    ¬ Colors (step (L:=L) (N:=tower (n+n))) n L C q := by
  intro h
  let B := Symbol L (tower (n+n))
  let ord : LinearOrder B := LinearOrder.lift' (Fintype.equivFin B)
    (Fintype.equivFin B).injective
  have e := clique hL (lower_log hn hL le_rfl h)
  have := tower_strictMono.le_iff_le.mp e
  have := Nat.div_le_self n L
  omega


/-- For a prescribed first bad scale L we may take an unrestricted second
coordinate and a clock advancing one step modulo L. -/
theorem first_bad_scale (hL : 1 ≤ L) :
    (∀ r : ℕ, 1 ≤ r → r < L → ∃ q C, ∀ n : ℕ,
      Colors (step (L:=L) (N:=tower (n+n))) n r C q) ∧
    (∀ q C : ℕ, ∃ m : ℕ, ∀ n, m ≤ n →
      ¬ Colors (step (L:=L) (N:=tower (n+n))) n L C q) := by
  constructor
  · intro r hr hl
    let Q := tower (L + 4 + 10*r*r+30)
    choose E he using fun n : ℕ =>
      finite_components (step (L:=L) (N:=tower (n+n))) n r
    refine ⟨Q,max (30*r) ((Finset.range (20*r+1)).sup E),fun n => ?_⟩
    by_cases hn : 20*r < n
    · refine (upper_log (a := L+4) (serial hL) hr hn ?_).diameter (le_max_left _ _)
      intro j lo hi
      exact (start_phase lo (hi.trans_lt hl)).palette
        ((show L ≤ L+4+n/j+1 from ((Nat.le_add_right L 4).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)).trans (tower_ge _))
    · have hq : 2 ≤ Q :=
        (show 2 ≤ L+4+10*r*r+30+1 by omega).trans (tower_ge _)
      exact ((he n).palette hq).diameter
        (le_max_of_le_right (Finset.le_sup (f := E) (Finset.mem_range.mpr (by omega))))
  · intro q C
    refine ⟨20*(L+1)*(C+L) + logstar q+10*L+21,fun n hn => ?_⟩
    exact fails hL (by omega) (by omega)

end Levels
end ShiftGraphs
