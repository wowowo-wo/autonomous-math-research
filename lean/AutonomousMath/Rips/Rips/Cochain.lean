import Mathlib.Topology.MetricSpace.Defs
import Mathlib.LinearAlgebra.Pi

namespace Rips.Lower
variable {X Y K : Type} [Field K]
def delta (f : List X → K) : List X → K
  | [] => 0
  | x::xs => f xs - delta (fun l => f (x::l)) xs

def prism (a b : X) (f : List (X × Y) → K) : List Y → K
  | [] => 0
  | y::ys => f ((a,y)::(b,y)::ys.map (Prod.mk b)) -
    prism a b (fun l => f ((a,y)::l)) ys

def small [MetricSpace X] (r : ℝ) (l : List X) :=
  ∀ x ∈ l, ∀ y ∈ l, dist x y ≤ r

def cup (p : X → X → K) (f : List Y → K) : List (X × Y) → K
  | x::y::xs => p x.1 y.1 * f (y.2 :: xs.map Prod.snd)
  | _ => 0

end Rips.Lower
