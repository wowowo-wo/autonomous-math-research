import Rips.Stage
namespace Rips
open Finset Classical
noncomputable section

variable {X : Type} [MetricSpace X] {m : ℕ}

structure Layers (Q : ℕ) (r : Fin m → ℝ) (S : Finset (Fin m))
    (g : X → X) (f : Fin m → X → X) : Prop where
  parent : ∀ i ∈ S, ∀ x, g (f i x) = g x
  radius : ∀ i ∈ S, ∀ x, dist x (f i x) ≤ 4096*Q*r i
  nested : ∀ i ∈ S, ∀ j ∈ S, i ≤ j → ∀ x y, f i x = f i y → f j x = f j y

theorem Layers.push {Q : ℕ} {r : Fin m → ℝ} {S : Finset (Fin m)}
    {g p : X → X} {f : Fin m → X → X} {a : Fin m}
    (h : Layers Q r (S.erase a) p f) (hmax : ∀ j ∈ S, j ≤ a)
    (hp : ∀ y, g (p y) = g y ∧ dist y (p y) ≤ 4096*Q*r a) :
    Layers Q r S g (fun i => if i = a then p else f i) := by
  constructor
  · intro i hi x
    split
    · exact (hp x).1
    rename_i ne
    rw [← (hp (f i x)).1,h.parent i (mem_erase.mpr ⟨ne,hi⟩), (hp x).1]
  · intro i hi x
    split
    · rename_i e; subst i;exact (hp x).2
    rename_i ne
    exact h.radius i (mem_erase.mpr ⟨ne,hi⟩) x
  intro i hi j hj hij x y eq
  by_cases same : i = j
  · subst i;exact eq
  have ne : i ≠ a := fun e => same (le_antisymm hij ((hmax j hj).trans_eq e.symm))
  have ei := mem_erase.mpr ⟨ne,hi⟩
  rw [ite_eq_right ne] at eq
  split
  · rw [← h.parent i ei x,eq,h.parent i ei y]
  rename_i ne'
  exact h.nested i ei j (mem_erase.mpr ⟨ne',hj⟩) hij x y eq

end
end Rips
