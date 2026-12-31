import Exactness.Residual

namespace Exactness
open Classical Finset Filter Topology
noncomputable section
variable {X I : Type} [LinearOrder I] (μ ν : Charge X) (C : I → Set X)

theorem approx (J : Finset I) :
    Tendsto (fun F => ∑ i ∈ J, μ.mass (remnant C F i)) atTop (𝓝 (∑ i ∈ J, atom μ C i)) := by
  apply tendsto_finsetSum
  intro i _
  apply tendsto_atTop_ciInf
  · exact fun _ _ h => μ.mono (remnant_antitone C h i)
  exact ⟨0,by rintro _ ⟨_,rfl⟩; exact μ.pos _⟩

theorem cut_mass (J F : Finset I) (h : J ⊆ F) :
    μ.mass (cover (remnant C F) J) = ∑ i ∈ J, μ.mass (remnant C F i) := by
  induction J using Finset.induction_on_max with
  | empty =>
    rw [sum_empty,show cover (remnant C F) ∅ = ∅ by ext; simp [cover],μ.empty]
  | @insert a J ha ih =>
    have an : a ∉ J := fun h => lt_irrefl a (ha _ h)
    have sub : J ⊆ F := (subset_insert _ _).trans h
    have dis : Disjoint (remnant C F a) (cover (remnant C F) J) := by
      apply Set.disjoint_left.mpr
      rintro x hx ⟨i,hi,xi⟩
      exact hx.2 ⟨i,mem_filter.mpr ⟨sub hi,ha i hi⟩,xi.1⟩
    rw [show cover (remnant C F) (insert a J) =
        remnant C F a ∪ cover (remnant C F) J by ext; simp [cover],
      μ.add _ _ dis,ih sub,sum_insert an]

theorem cut_le (J : Finset I) {δ : ℝ} (h : ∀ A, μ.mass A ≤ ν.mass A + δ) :
    ∑ i ∈ J, atom μ C i ≤ ∑ i ∈ J, atom ν C i + δ := by
  apply le_of_tendsto_of_tendsto (approx μ C J) ((approx ν C J).add_const δ)
  filter_upwards [eventually_ge_atTop J] with F hF
  change ∑ i ∈ J, μ.mass (remnant C F i) ≤ ∑ i ∈ J, ν.mass (remnant C F i) + δ
  rw [← cut_mass μ C J F hF,← cut_mass ν C J F hF]
  exact h _

theorem atom_sum_le (J : Finset I) : ∑ i ∈ J, atom μ C i ≤ 1 := by
  apply (sum_le_sum fun i _ => atom_le μ C J i).trans
  rw [← finite_mass]
  exact μ.le_one _

end
end Exactness
