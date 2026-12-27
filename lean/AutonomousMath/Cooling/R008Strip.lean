import R008Range
namespace Cooling64.Strip
open Cooling63
structure Params where
  m : Nat
  s : Nat
  size : 3 ≤ m
  pos : 1 ≤ s
  ok : 3*s ≤ m+1

variable (p : Params)

def Top (x : Nat) := 3 ≤ x ∧ x < p.m ∧ (x+1 < p.m ∨ 3*p.s ≤ p.m) ∧ (x > 3*p.s ∨ x%3 ≠ 2)
instance (x : Nat) : Decidable (Top p x) := by unfold Top; infer_instance
def TriAt (x : Nat) := x ≤ 3*p.s ∧ x%3=0
instance (x : Nat) : Decidable (TriAt p x) := by unfold TriAt; infer_instance

def Allowed (x : Nat × Nat) := x.1 ≤ p.m ∧ (x.2=0 ∨ x.2=1 ∧ Top p x.1)
abbrev Point := {x : Nat × Nat // Allowed p x}

def stem (x : Nat) (h : x ≤ p.m) : Point p := ⟨(x,0),h,Or.inl rfl⟩
def R (a : Point p) := a.val.1
def F (a : Point p) := a.val.2
def L (a : Point p) := R p a - (if TriAt p (R p a) then F p a else 0)
def Dist (a b : Point p) : Nat :=
  if a=b then 0 else F p a + F p b + ((L p a - R p b) + (L p b - R p a))

theorem shape (a : Point p) :
    L p a ≤ R p a ∧ R p a ≤ L p a + F p a ∧ R p a ≤ p.m ∧ F p a ≤ 1 ∧
    F p a ≤ L p a ∧ R p a + F p a ≤ p.m ∧
    (F p a=0 ∨ (F p a=1 ∧ Top p (R p a))) := by
  have h := a.property
  unfold Allowed Top at h
  unfold L R F Top
  split <;> omega

theorem zero (a b : Point p) : Dist p a b=0 ↔ b=a := by
  by_cases e : a=b
  · subst b; simp [Dist]
  have := shape p a
  have := shape p b
  unfold Dist; rw [ite_eq_right e]
  refine iff_of_false (fun h => e ?_) (Ne.symm e)
  apply Subtype.ext; apply Prod.ext
  · change R p a = R p b; omega
  change F p a = F p b; omega

theorem sym (a b : Point p) : Dist p a b=Dist p b a := by
  by_cases e : a=b
  · subst b; rfl
  simp only [Dist,ite_eq_right e,ite_eq_right (Ne.symm e)]; omega

theorem tri (a b c : Point p) : Dist p a c ≤ Dist p a b + Dist p b c := by
  by_cases ab : a=b
  · subst b; omega
  by_cases bc : b=c
  · subst c; omega
  have := shape p b
  simp only [Dist,ite_eq_right ab,ite_eq_right bc]
  split <;> omega

theorem toStem (u : Point p) (x : Nat) (h : x ≤ p.m) :
    Dist p u (stem p x h) = F p u + ((L p u-x)+(x-R p u)) := by
  unfold Dist
  split
  · next e => rw [e]; simp [L,R,F,stem]
  · by_cases e : TriAt p x <;> simp [L,R,F,stem,e]

theorem predecessor (a b : Point p) (ne : a ≠ b) :
    ∃ z, Dist p z b = 1 ∧ Dist p a z + 1 = Dist p a b := by
  obtain ⟨la,ra,ma,fa,_,_,_⟩ := shape p a
  obtain ⟨lb,rb,mb,fb,_,_,_⟩ := shape p b
  by_cases leaf : F p b=1
  · let x := min (R p b) (max (L p b) (R p a))
    refine ⟨stem p x (by unfold x; omega),?_,?_⟩
    · rw [sym,toStem]; unfold x; omega
    · rw [toStem,Dist,ite_eq_right ne]; unfold x; omega
  by_cases lt : R p a < R p b
  · refine ⟨stem p (R p b-1) (by omega),?_,?_⟩
    · rw [sym,toStem]; omega
    · rw [toStem,Dist,ite_eq_right ne]; omega
  by_cases gt : R p b < L p a
  · refine ⟨stem p (R p b+1) (by omega),?_,?_⟩
    · rw [sym,toStem]; omega
    · rw [toStem,Dist,ite_eq_right ne]; omega
  have : Dist p a b ≠ 0 := fun h => ne ((zero p _ _).mp h).symm
  have ab : Dist p a b = 1 := by unfold Dist at *; rw [ite_eq_right ne] at *; omega
  exact ⟨a,ab,by rw [(zero p a a).mpr rfl]; omega⟩
theorem cross (P : Point p → Prop) (a : Point p) (ha : P a) (b : Point p)
    (hb : ¬P b) : ∃ x y, P x ∧ ¬P y ∧ Dist p x y = 1 := by
  have ne : a ≠ b := by intro e; rw [e] at ha; contradiction
  obtain ⟨z,zb,eq⟩ := predecessor p a b ne
  by_cases h : P z
  · exact ⟨z,b,h,hb,zb⟩
  exact cross P a ha z h
termination_by Dist p a b
decreasing_by omega

def graph : Space (Point p) where
  d := Dist p
  self := fun x => (zero p x x).mpr rfl
  sym := sym p
  sep := by intro a b e; have : Dist p a b ≠ 0 := fun h => e ((zero p a b).mp h).symm; omega
  tri := tri p
  cut := by rintro P ⟨a,ha⟩ ⟨b,hb⟩; exact cross p P a ha b hb
  neighbor := by
    intro b
    have := p.size
    by_cases h : b.val.1=0
    · obtain ⟨z,zb,_⟩ := predecessor p (stem p 1 (by omega)) b
        (by intro e; rw [← e] at h; simp [stem] at h)
      exact ⟨z,(sym p _ _).trans zb⟩
    obtain ⟨z,zb,_⟩ := predecessor p (stem p 0 (by omega)) b
      (by intro e; rw [← e] at h; simp [stem] at h)
    exact ⟨z,(sym p _ _).trans zb⟩

theorem geo : Shortest (graph p) := by
  constructor
  · exact zero p
  intro a b k
  constructor
  · intro h
    by_cases e : a=b
    · subst b; exact ⟨a,by rw [Space.self]; omega,by unfold Near; rw [Space.self]; omega⟩
    obtain ⟨z,zb,eq⟩ := predecessor p a b e
    change Dist p a b ≤ k+1 at h
    exact ⟨z, show Dist p a z ≤ k by omega, Nat.le_of_eq zb⟩
  rintro ⟨z,az,zb⟩
  unfold Near at zb
  have := (graph p).tri a z b
  omega


#print axioms geo
end Cooling64.Strip
