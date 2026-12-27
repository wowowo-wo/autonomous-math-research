import R006Lower
namespace Four

def climb (r t : Nat) := min t (2*r-t)
def route (r t : Nat) : V :=
  if t ≤ 2*r then (0, climb r t)
  else if t ≤ 4*r+1 then (1,climb r (t-(2*r+1)))
  else if t ≤ 6*r+2 then (2,climb r (t-(4*r+2)))
  else (3,climb r (t-(6*r+3)))

theorem rise (r t : Nat) : (route r t).2 ≤ r := by
  unfold route
  repeat' split
  all_goals simp only [climb] <;> omega

theorem core_pair {i j : I} {x y : Nat} (a : x=0) (b : y=0) : step (i,x) (j,y) := by
  subst x;subst y;exact coreStep _ _

theorem routeLegal (r : Nat) : Legal r (route r) := by
  intro t
  refine ⟨Nat.le_trans (rise r t) (by omega),?_⟩
  unfold route
  repeat' split
  all_goals unfold climb
  all_goals first | omega | (apply along <;> omega) | (apply core_pair <;> omega)

theorem visit (r : Nat) (i : I) : ∃ t, route r t = (i,r) := by
  have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := (by decide : ∀ j : I, j=0 ∨ j=1 ∨ j=2 ∨ j=3) i
  rcases this with rfl|rfl|rfl|rfl
  · exact ⟨r,by simp [route,climb,show r ≤ 2*r by omega];omega⟩
  · exact ⟨3*r+1,by simp [route,climb,show ¬ 3*r+1 ≤ 2*r by omega,show 3*r+1 ≤ 4*r+1 by omega];omega⟩
  · exact ⟨5*r+2,by simp [route,climb,show ¬ 5*r+2 ≤ 2*r by omega,show ¬ 5*r+2 ≤ 4*r+1 by omega,show 5*r+2 ≤ 6*r+2 by omega];omega⟩
  · exact ⟨7*r+3,by simp [route,climb,show ¬ 7*r+3 ≤ 2*r by omega,show ¬ 7*r+3 ≤ 4*r+1 by omega,show ¬ 7*r+3 ≤ 6*r+2 by omega];omega⟩

theorem upper (r : Nat) : Wins r (r+1) := by
  refine ⟨route r,routeLegal r,?_⟩
  rintro ⟨f,leg,av⟩
  have deep (t : Nat) : 0 < (f t).2 := by
    have a := (av t).1
    have b := rise r t
    by_cases h : (f t).2=0
    · simp only [d,h,ite_true] at a
      split at a <;> split at a <;> omega
    omega
  have fix (t : Nat) : (f t).1=(f 0).1 := by
    induction t with
    | zero => rfl
    | succ t ih =>
      exact (edge_pos (deep t) (deep (t+1)) (leg t).2).1.symm.trans ih
  obtain ⟨t,e⟩ := visit r (f 0).1
  have h := (av t).1
  have g := (leg t).1
  unfold valid at g
  rw [e,← fix t, show f t = ((f t).1,(f t).2) from rfl] at h
  simp only [same] at h
  omega

theorem radius {r : Nat} (hr : 0 < r) :
    Wins r (r+1) ∧ ∀ s, s < r+1 → ¬Wins r s := by
  refine ⟨upper _,?_⟩
  rintro s hs ⟨c,hc,bad⟩
  obtain ⟨f,hf,av⟩ := lower hr hc
  apply bad
  refine ⟨f,hf,?_⟩
  intro t
  have := av t;omega
end Four
