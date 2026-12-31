import Exactness.Barycentric

namespace Exactness
open Classical Finset
noncomputable section
variable {I : Type}

def law (J : Finset I) (hj : J.Nonempty) : Row I where
  weight i := if i ∈ J then 1/(J.card:ℝ) else 0
  pos i := by split <;> positivity
  total := by
    have p : (0:ℝ) < J.card := by exact_mod_cast Finset.card_pos.mpr hj
    convert hasSum_sum_of_ne_finset_zero (s := J)
      (f := fun i => if i ∈ J then 1/(J.card:ℝ) else 0) (fun i h => by simp [h]) using 1
    · simp [p.ne']
    · infer_instance

theorem law_flat (J : Finset I) (hj : J.Nonempty) : Flat (law J hj) (1/J.card) := by
  have p : (0:ℝ) < J.card := by exact_mod_cast Finset.card_pos.mpr hj
  refine ⟨⟨J,fun i hi => by simp [law,hi]⟩,by positivity,?_⟩
  intro i
  by_cases hi : i ∈ J <;> simp [law,hi]

end
end Exactness

namespace Exactness
open Classical Finset
variable {I : Type}

theorem Flat.support {p : Row I} {c : ℝ} (hp : Flat p c) :
    ∃ J : Finset I, J.Nonempty ∧ (∀ i, i ∈ J ↔ p.weight i ≠ 0) ∧ (J.card:ℝ)*c = 1 := by
  obtain ⟨K,hk⟩ := hp.1
  let J := K.filter fun i => p.weight i ≠ 0
  have e (i) : i ∈ J ↔ p.weight i ≠ 0 :=
    ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr
      ⟨Classical.byContradiction fun hi => h (hk i hi),h⟩⟩
  have eq := p.sum_eq J fun i hi => not_not.mp (mt (e i).mpr hi)
  rw [sum_congr rfl (fun i hi => (hp.2.2 i).resolve_left ((e i).mp hi)),sum_const,nsmul_eq_mul] at eq
  refine ⟨J,?_,e,eq⟩
  by_contra hn
  rw [not_nonempty_iff_eq_empty.mp hn] at eq
  simp at eq

end Exactness
