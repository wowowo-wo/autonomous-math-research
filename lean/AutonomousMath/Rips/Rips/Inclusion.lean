import Rips.Natural
import Rips.Contiguous
import Rips.Linear
import Rips.Sandwich
import Mathlib.Data.Nat.Log

namespace Rips
open Finset Classical
noncomputable section

variable {X : Type}

structure Complex (K : Finset (Finset X)) : Prop where
  nonempty : ∀ s ∈ K, s.Nonempty
  down : ∀ s ∈ K, ∀ u : Finset X, u.Nonempty → u ⊆ s → u ∈ K

structure Retracts (K H : Finset (Finset X)) (p : X → X) : Prop where
  small : Complex K
  large : Complex H
  sub : K ⊆ H
  back : ∀ s ∈ H, s.image p ∈ K
  chain : Relation.ReflTransGen (Touch K) id p
  step : Touch H id p

variable [Fintype X] [MetricSpace X] {m Q : ℕ} {r : Fin m → ℝ} {π : Fin m → X → X}

theorem projected (t : ℝ) : Complex (level π r t) := by
  refine ⟨level_nonempty t,?_⟩
  intro s hs u hu sub
  cases e : last r t with
  | none =>
    rw [level_none π r t e] at hs ⊢
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
    have eq : u = {x} := eq_singleton_iff_nonempty_unique_mem.mpr
      ⟨hu,fun y hy => mem_singleton.mp (sub hy)⟩
    exact mem_image.mpr ⟨x,hx,eq.symm⟩
  | some i =>
    rw [level_some π r t i e] at hs ⊢
    obtain ⟨x,hx⟩ := (mem_active.mp hs).2
    exact mem_active.mpr ⟨hu,x,sub.trans hx⟩
theorem retracts (h : Good Q π r) (pos : ∀ i, 0 < r i) (strict : StrictMono r)
    (t : ℝ) : Retracts (F π r t) (Hull π r t) (proj π r t) := by
  refine ⟨⟨fun s => F_nonempty s,fun _ hs _ hu sub => F_down hs hu sub⟩,
    ⟨fun s hs => ((mem_Hull π r t s).mp hs).1,?_⟩,?_,?_,
    F_chain h.late h.early pos strict t,?_⟩
  · intro s hs u hu sub
    refine (mem_Hull π r t u).mpr ⟨hu,?_⟩
    exact (projected (π := π) (r := r) t).down _ ((mem_Hull π r t s).mp hs).2 _
      (hu.image _) (image_subset_image sub)
  · intro s hs
    exact (mem_Hull π r t s).mpr ⟨F_nonempty s hs,F_level h.late pos strict t s hs⟩
  · intro s hs
    exact level_F t ((mem_Hull π r t s).mp hs).2
  intro s hs
  rw [image_id]
  exact Hull_contiguous h.late t s hs

end
end Rips
