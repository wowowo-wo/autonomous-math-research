import Twelve
namespace Boyles.Lift

-- Coordinates 1,...,m-1 are the actual lamps; the board is zero off the square.
def Inside (m x : Int) := 0<x ∧ x<m

def QuietSquare (m : Int) (f : Board) :=
  (∀ i j, ¬(Inside m i ∧ Inside m j) → f i j=false) ∧
  ∀ i j, Inside m i → Inside m j → add (X 1 f) (Y 1 f) i j=f i j

def fold (m x : Int) := min (x%(2*m)) (2*m-x%(2*m))
def reflect (m : Int) (f : Board) : Board := fun i j => f (fold m i) (fold m j)

variable {m : Int} {f : Board}

theorem foldFix {i : Int} (u : Inside m i) : fold m i=i := by
  unfold Inside at u
  unfold fold
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem foldZero (m : Int) (h : 0<m) : fold m 0=0 ∧ fold m m=m := by
  unfold fold
  rw [Int.zero_emod,Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem foldPeriod (m x : Int) : fold m (x+2*m)=fold m x := by
  unfold fold
  have t := Int.add_mul_emod_self_right x 1 (2*m)
  rw [Int.one_mul] at t
  rw [t]

theorem foldStep (h : 0<m) (x : Int) :
    (¬Inside m (fold m x) ∧ fold m (x+1)=fold m (x-1)) ∨
    (Inside m (fold m x) ∧
      ((fold m (x+1)=fold m x+1 ∧ fold m (x-1)=fold m x-1) ∨
       (fold m (x+1)=fold m x-1 ∧ fold m (x-1)=fold m x+1))) := by
  have pos : 0<2*m := by omega
  have lo := Int.emod_nonneg x (by omega : 2*m≠0)
  have hi := Int.emod_lt_of_pos x pos
  unfold Inside fold
  rw [←Int.emod_add_emod x (2*m) 1,←Int.emod_sub_emod x (2*m) 1]
  generalize x%(2*m)=r at *
  by_cases a : r=0
  · subst r
    have t : (0-1:Int)%(2*m)=2*m-1 := by
      rw [←Int.add_mul_emod_self_right (0-1) 1 (2*m),Int.one_mul,
        Int.emod_eq_of_lt (by omega) (by omega)];omega
    rw [t,Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  rw [Int.emod_eq_of_lt (a:=r-1) (b:=2*m) (by omega) (by omega)]
  by_cases b : r+1=2*m
  · rw [b,Int.emod_self];omega
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem liftEq (h : 0<m) (u : QuietSquare m f) : Eqn 1 (reflect m f) := by
  unfold Eqn
  funext i j
  simp only [add,X,Y,reflect]
  rcases foldStep h i with ⟨a,e⟩|⟨a,e⟩
  · simp [e,show ∀ y, f (fold m i) y=false from fun y => u.1 _ _ (fun w => a w.1)]
  rcases foldStep h j with ⟨b,t⟩|⟨b,t⟩
  · simp [t,show ∀ y, f y (fold m j)=false from fun y => u.1 _ _ (fun w => b w.2)]
  have z := u.2 _ _ a b
  simp only [add,X,Y] at z
  rcases e with ⟨e1,e2⟩|⟨e1,e2⟩ <;> rcases t with ⟨t1,t2⟩|⟨t1,t2⟩ <;>
    simpa only [e1,e2,t1,t2,Bool.xor_comm] using z

#print axioms liftEq
end Boyles.Lift
