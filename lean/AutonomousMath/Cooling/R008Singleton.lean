import R008Range
namespace Cooling63

def SingletonNear (_ _ : Unit) := True
def SingletonProduct (x y : Unit × Fin 4) := x.2=y.2 ∨ path4 x.2 y.2

theorem singletonValue : Value SingletonNear 1 := by
  constructor
  · intro q f play
    by_cases big : 1<q
    · have dead : Cold SingletonNear f (q-1) (f (q-1)) := by
        rw [show q-1=q-2+1 by omega]
        exact Or.inl (Subsingleton.elim _ _)
      exact False.elim (play.2 (by omega) dead)
    omega
  exact ⟨fun _ => (),by intro j hj;omega,by simp [Cold]⟩

def shortRun (i : Nat) : Unit × Fin 4 := ((), if i=0 then 0 else if i=1 then 2 else 3)

theorem threeRounds : Plays SingletonProduct 3 shortRun := by
  constructor
  · intro j hj
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
    · simp [Cold]
    simp [Cold,SingletonProduct,shortRun,path4]
  intro _
  change ¬ Cold SingletonProduct shortRun 2 (shortRun 2)
  simp [Cold,SingletonProduct,shortRun,path4]
  decide

theorem nearRefl (x : Unit × Fin 4) : SingletonProduct x x := Or.inl rfl

theorem singletonProductValue : Value SingletonProduct 3 := by
  refine ⟨?_,shortRun,threeRounds⟩
  intro q f w
  by_cases big : 3<q
  · have far01 : ¬SingletonProduct (f 0) (f 1) :=
      fun e => w.1 1 (by omega) ⟨f 0,Or.inl rfl,e⟩
    have far02 : ¬SingletonProduct (f 0) (f 2) :=
      fun e => w.1 2 big ⟨f 0,Or.inr ⟨f 0,Or.inl rfl,nearRefl _⟩,e⟩
    have far12 : ¬SingletonProduct (f 1) (f 2) :=
      fun e => w.1 2 big ⟨f 1,Or.inl rfl,e⟩
    unfold SingletonProduct path4 at *
    omega
  omega

#print axioms singletonProductValue
end Cooling63
