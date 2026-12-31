import Exactness.Charge
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Topology.Compactness.Compact

namespace Exactness
open Filter Topology
variable {X : Type}

theorem Charge.limit {ι : Type} (U : Ultrafilter ι) (μ : ι → Charge X) :
    ∃ ν : Charge X, ∀ A, Tendsto (fun i => (μ i).mass A) U (𝓝 (ν.mass A)) := by
  have coord (A : Set X) : ∃ a ∈ Set.Icc (0:ℝ) 1,
      Tendsto (fun i => (μ i).mass A) U (𝓝 a) := by
    apply isCompact_Icc.ultrafilter_le_nhds' (U.map fun i => (μ i).mass A)
    exact Filter.Eventually.of_forall (f := (U : Filter ι)) fun i =>
      show (μ i).mass A ∈ Set.Icc (0:ℝ) 1 from ⟨(μ i).pos A,(μ i).le_one A⟩
  choose a bounds conv using coord
  have all : a Set.univ = 1 := by
    apply tendsto_nhds_unique (conv Set.univ)
    simpa only [Charge.all] using
      (tendsto_const_nhds (x := (1:ℝ)) (f := (U : Filter ι)))
  have add (A B : Set X) (h : Disjoint A B) : a (A ∪ B) = a A + a B := by
    apply tendsto_nhds_unique (conv (A ∪ B))
    exact ((conv A).add (conv B)).congr' (Eventually.of_forall fun i => ((μ i).add A B h).symm)
  exact ⟨⟨a,fun A => (bounds A).1,all,add⟩,conv⟩

theorem compact (C : X → Set X) (δ : X → X → ℝ)
    (h : ∀ F : Finset X, ∃ μ : X → Charge X, (∀ x ∈ F, (μ x).mass (C x) = 1) ∧
      ∀ x ∈ F, ∀ y ∈ F, ∀ A, (μ x).mass A ≤ (μ y).mass A + δ x y) :
    ∃ ν : X → Charge X, (∀ x, (ν x).mass (C x) = 1) ∧
      ∀ x y A, (ν x).mass A ≤ (ν y).mass A + δ x y := by
  classical
  choose μ support bound using h
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  have mem (x : X) : ∀ᶠ F in (U : Filter (Finset X)), x ∈ F :=
    (eventually_finset_mem_atTop x).filter_mono (Ultrafilter.of_le _)
  choose ν conv using fun x => Charge.limit U (fun F => μ F x)
  refine ⟨ν,?_,?_⟩
  · intro x
    apply tendsto_nhds_unique (conv x (C x))
    exact tendsto_const_nhds.congr' ((mem x).mono fun F hx => (support F x hx).symm)
  · intro x y A
    apply le_of_tendsto_of_tendsto (conv x A) ((conv y A).add tendsto_const_nhds)
    exact ((mem x).and (mem y)).mono fun F e => bound F x e.1 y e.2 A

end Exactness
