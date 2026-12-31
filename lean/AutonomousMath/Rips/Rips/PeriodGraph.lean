import Rips.Pairing
import Rips.RouteMetric
import Rips.Greedy

namespace Rips.Lower

variable {X I K : Type} [Field K] {G : Graph X (I → ℤ)}

private theorem integrate_route (link : Linked G) (sym : Sym G) {g : ℕ}
    (safe : Safe G g) (hg : 2 ≤ g) {m : ℕ} {x y : X} {a : I → ℤ}
    (r : Route G m x y a) :
    ∃ L : (X → X → K) →ₗ[K] K,
      (∀ f, (∀ u v, len link u v ≤ 1 → f u v = 0) → L f = 0) ∧
      (∀ f : X → K, L (fun u v => f v - f u) = f y - f x) ∧
      ∀ j, L (fun u v => (period link u v j : K)) = a j := by
  induction r with
  | nil => exact ⟨0,fun _ _ => rfl,fun _ => (sub_self _).symm,fun _ => (Int.cast_zero).symm⟩
  | @cons x y z a b n e _ ih =>
    obtain ⟨L,zero,diff,coord⟩ := ih
    let ev : (X → X → K) →ₗ[K] K :=
      { toFun := fun f => f x y
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    have step := Route.single e
    refine ⟨ev + L,?_,?_,?_⟩
    · intro f hf
      change f x y + L f = 0
      rw [hf x y (len_le link step),zero f hf,add_zero]
    · intro f
      change f y - f x + L (fun u v => f v - f u) = _
      rw [diff]
      abel
    · intro j
      change (period link x y j : K) + L (fun u v => (period link u v j : K)) = ((a j + b j : ℤ) : K)
      rw [coord,short_eq link sym safe step hg,Int.cast_add]

theorem uniform_graph (n d s : ℕ) (hs : 1 ≤ s)
    (small : 2*(4*(d+1)+1)^(6*s) < n) :
    ∃ _ : MetricSpace (Fin n), ∀ (K : Type) [Field K],
      Nonempty (Periods (Fin n) K (Fin (d*n)) (2*(s:ℝ))) := by
  let c : Fin (d*n) → Fin (d*n) → ℤ := fun i j => if i = j then 1 else 0
  obtain ⟨G,sym,safe,link,edges⟩ := greedy n d (6*s) small c
  let _ : MetricSpace (Fin n) := metric link sym
  refine ⟨metric link sym,?_⟩
  intro K inst
  have loops (i : Fin (d*n)) :
      ∃ L : (Fin n → Fin n → K) →ₗ[K] K,
        (∀ f, (∀ u v, dist u v ≤ 1 → f u v = 0) → L f = 0) ∧
        (∀ f : Fin n → K, L (fun u v => f v - f u) = 0) ∧
        ∀ j, L (fun u v => (period link u v j : K)) = c i j := by
    obtain ⟨x,y,e⟩ := edges i
    obtain ⟨m,h⟩ := link y x
    have r := Route.cons e h
    rw [add_zero] at r
    obtain ⟨L,zero,diff,coord⟩ := integrate_route (K := K) link sym safe (by omega) r
    refine ⟨L,fun f hf => zero f (fun u v huv => hf u v ?_),fun f => (diff f).trans (sub_self _),coord⟩
    change (len link u v : ℝ) ≤ 1
    exact_mod_cast huv
  choose L zero kills dual using loops
  refine ⟨⟨fun j u v => (period link u v j : K),?_,?_,L,zero,kills,?_⟩⟩
  · intro j x y z hxy hyz hxz
    have bound (u v : Fin n) (h : dist u v ≤ 2*(s:ℝ)) : len link u v ≤ 2*s := by
      change (len link u v : ℝ) ≤ 2*(s:ℝ) at h
      exact_mod_cast h
    rw [← Int.cast_add]
    exact congrArg (fun a : Fin (d*n) → ℤ => (a j : K)) (cocycle link sym safe x y z (by
      have := bound x y hxy
      have := bound y z hyz
      have := bound x z hxz
      omega))
  · intro j x
    rw [short_eq link sym safe (.nil x) (by omega),Pi.zero_apply,Int.cast_zero]
  · intro i j
    rw [dual]
    by_cases h : i = j <;> simp [c,h]

theorem period_graph (K : Type) [Field K] (n d s : ℕ) (hs : 1 ≤ s)
    (small : 2*(4*(d+1)+1)^(6*s) < n) :
    ∃ _ : MetricSpace (Fin n), Nonempty (Periods (Fin n) K (Fin (d*n)) (2*(s:ℝ))) := by
  obtain ⟨m,h⟩ := uniform_graph n d s hs small
  exact ⟨m,h K⟩

end Rips.Lower
