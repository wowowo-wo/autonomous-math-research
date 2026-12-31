import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Powerset

namespace DeckOne
open Finset

abbrev Board (m : ℕ) := Fin m → Finset (Fin m)

def balanced (m k : ℕ) : Finset (Board m) :=
  univ.filter fun B => (∀ x, (B x).card = k) ∧
    (∀ y, (univ.filter fun x => y ∈ B x).card = k)

end DeckOne
