import CompletionSets.NecessityDecompose

/-! # Necessity of additive vertex allowances

The test is applied only to boxes defined by at most two disjoint exact
pairs and a common positive floor and ceiling elsewhere. Their lower
endpoints are attained separately by strict metrics. This argument works
on an arbitrary ground set.
-/

namespace CompletionSets

theorem star_of_approx {X : Type*} {w : Table X} (nn : ∀ x y, 0 ≤ w x y)
    (sym : ∀ x y, w x y = w y x) (test : Necessity.ApproxTest w) : Star w :=
  Necessity.decompose nn sym (Necessity.triangle nn sym test) (Necessity.balance nn sym test)

theorem star_of_endpoint {X : Type*} {w : Table X} (nn : ∀ x y, 0 ≤ w x y)
    (sym : ∀ x y, w x y = w y x) (test : EndpointTest w) : Star w :=
  star_of_approx nn sym (Necessity.weaken nn test)

end CompletionSets
