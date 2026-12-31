import Rips.Covers
import Rips.Representatives

namespace Rips
open Classical Finset
noncomputable section
variable {X : Type} {m : ℕ}

def cone (π : X → X) (s : Finset X) : Finset (Finset X) :=
  (s ∪ s.image π).powerset.erase ∅

def start (X : Type) [Fintype X] : Finset (Finset X) :=
  univ.image (fun x : X => {x})

variable [Fintype X] [MetricSpace X] (π : Fin m → X → X) (r : Fin m → ℝ)

def prior (i : Fin m) : Finset (Finset X) :=
  if h : 0 < i.val then active (π ⟨i.val-1,by omega⟩) (r ⟨i.val-1,by omega⟩)
  else start X

def added (i : Fin m) := active (π i) (r i) ∪ (prior π r i).biUnion (cone (π i))

def full := start X ∪ univ.biUnion (added π r)

end
end Rips
