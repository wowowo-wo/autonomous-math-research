import Quadrant
namespace Boyles.Lift

def edge (j : Nat) : Int := 2*((3^(j+1):Nat):Int)

theorem offset (j : Nat) : ∃ k : Nat, edge j=6+12*(k:Int) := by
  induction j with
  | zero => exact ⟨0,rfl⟩
  | succ j ih =>
    obtain ⟨k,h⟩ := ih
    refine ⟨1+3*k,?_⟩
    unfold edge at *
    rw [Nat.pow_succ 3 (j+1),Int.natCast_mul]
    omega

theorem size (j : Nat) : 6≤edge j := by
  obtain ⟨k,h⟩ := offset j
  omega

theorem reduce (j : Nat) {f : Board} (u : QuietSquare (edge j) f) :
    Small (reflect (edge j) f) := by
  have h : 0<edge j := by have := size j;omega
  have q := liftEq h u
  have e : period (j+1)=2*edge j := by unfold period edge;omega
  have a : Px (period (j+1)) (reflect (edge j) f) := by
    intro x y;rw [e];simp only [reflect,foldPeriod]
  have b : Py (period (j+1)) (reflect (edge j) f) := by
    intro x y;rw [e];simp only [reflect,foldPeriod]
  obtain ⟨l,r⟩ := periodTwelve j q a b
  let F := reflect (edge j) f
  have move (x : Int) (k : Nat) :
      F x (6+12*(k:Int))=F x 6 ∧ F (6+12*(k:Int)) x=F 6 x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 6+12*((k+1:Nat):Int)=6+12*(k:Int)+12 by omega]
      exact ⟨(r _ _).trans ih.1,(l _ _).trans ih.2⟩
  obtain ⟨k,eq⟩ := offset j
  obtain ⟨s,t⟩ := foldZero _ h
  refine ⟨q,?_,?_,?_,?_⟩
  · intro i
    rw [reflect,s]
    exact u.1 _ _ (by unfold Inside;omega)
  · intro i
    have w := (move i k).1
    rw [←eq] at w
    unfold F at w;rw [←w,reflect,t]
    exact u.1 _ _ (by unfold Inside;omega)
  · intro i
    rw [reflect,s]
    exact u.1 _ _ (by unfold Inside;omega)
  intro i
  have w := (move i k).2
  rw [←eq] at w
  unfold F at w;rw [←w,reflect,t]
  exact u.1 _ _ (by unfold Inside;omega)

theorem unique (j : Nat) {f g : Board} (u : QuietSquare (edge j) f) (v : QuietSquare (edge j) g)
    (a : f 1 1=g 1 1) (b : f 1 2=g 1 2) : f=g := by
  have h := size j
  have e1 := foldFix (m:=edge j) (i:=1) (by unfold Inside;omega)
  have e2 := foldFix (m:=edge j) (i:=2) (by unfold Inside;omega)
  have eq := quadrant (reduce j u) (reduce j v) (by simp [reflect,e1,a]) (by simp [reflect,e1,e2,b])
  funext x y
  by_cases t : Inside (edge j) x ∧ Inside (edge j) y
  · simpa only [reflect,foldFix t.1,foldFix t.2] using eq x y
      (Int.le_of_lt t.1.1) (Int.le_of_lt t.2.1)
  exact (u.1 _ _ t).trans (v.1 _ _ t).symm

#print axioms reduce
#print axioms unique
end Boyles.Lift
