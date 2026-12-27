import Frontier
open Cooling65

def claw : Spider := ⟨3,fun _ => 1,fun _ _ _ => Nat.le_refl _⟩
def shortY : Spider := ⟨3,fun i => if i=1 then 1 else 2,by intro a _ _; split <;> omega⟩

#guard run claw 3
#guard !(run claw 4)
#eval run shortY 4

#print axioms run_iff
#print axioms Packing.normalForm
#print axioms Packing.liveBound
#print axioms Packing.memoBound

