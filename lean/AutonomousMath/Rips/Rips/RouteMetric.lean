import Rips.Routes
import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Data.Nat.Find

namespace Rips.Lower
open Classical
noncomputable section
variable {X A : Type} [AddCommGroup A] {G : Graph X A}

def Linked (G : Graph X A) := ∀ x y, ∃ m, Route G m x y 0

variable (link : Linked G)

theorem exists_route (x y : X) (l : Linked G) : ∃ m, ∃ a, Route G m x y a := by
  obtain ⟨m,h⟩ := l x y
  exact ⟨m,0,h⟩

def len (x y : X) := Nat.find (exists_route x y link)
def period (x y : X) := Classical.choose (Nat.find_spec (exists_route x y link))

theorem shortest (x y : X) : Route G (len link x y) x y (period link x y) :=
  Classical.choose_spec (Nat.find_spec (exists_route x y link))

theorem len_le {n : ℕ} {x y : X} {a : A} (h : Route G n x y a) :
    len link x y ≤ n := Nat.find_min' (exists_route x y link) ⟨a,h⟩

@[instance_reducible] def metric (s : Sym G) : MetricSpace X where
  dist x y := len link x y
  dist_self x := by
    exact_mod_cast Nat.eq_zero_of_le_zero (len_le link (.nil x))
  dist_comm x y := by
    exact_mod_cast le_antisymm (len_le link ((shortest link y x).reverse s))
      (len_le link ((shortest link x y).reverse s))
  dist_triangle x y z := by
    exact_mod_cast len_le link ((shortest link x y).append (shortest link y z))
  eq_of_dist_eq_zero := by
    intro x y eq
    have e : len link x y = 0 := by exact_mod_cast eq
    have r := shortest link x y
    rw [e] at r
    generalize period link x y = a at r
    cases r
    rfl

variable {g : ℕ} (s : Sym G) (h : Safe G g)
include s h
theorem short_eq {x y : X} {n : ℕ} {a : A} (r : Route G n x y a) (hn : 2*n ≤ g) :
    period link x y = a := by
  have l := len_le link r
  apply sub_eq_zero.mp
  rw [sub_eq_add_neg]
  exact h ((shortest link x y).append (r.reverse s)) (by omega)

theorem cocycle (x y z : X) (ht : len link x y + len link y z + len link x z ≤ g) :
    period link x y + period link y z = period link x z := by
  apply sub_eq_zero.mp
  rw [sub_eq_add_neg]
  exact h (((shortest link x y).append (shortest link y z)).append
    ((shortest link x z).reverse s)) ht

end
end Rips.Lower
