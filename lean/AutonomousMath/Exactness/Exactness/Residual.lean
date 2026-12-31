import Exactness.Charge

namespace Exactness
open Classical Finset
noncomputable section
variable {X I : Type} [LinearOrder I] (μ : Charge X) (C : I → Set X)

def cover (C : I → Set X) (F : Finset I) : Set X := {x | ∃ i ∈ F, x ∈ C i}

def remnant (C : I → Set X) (F : Finset I) (i : I) :=
  C i \ cover C (F.filter (· < i))

def atom (i : I) := ⨅ F : Finset I, μ.mass (remnant C F i)

theorem atom_le (F : Finset I) (i : I) : atom μ C i ≤ μ.mass (remnant C F i) :=
  ciInf_le ⟨0,by rintro _ ⟨_,rfl⟩; apply μ.pos⟩ F

theorem atom_nonneg (i : I) : 0 ≤ atom μ C i :=
  le_ciInf (fun _ => μ.pos _)

theorem remnant_antitone {F G : Finset I} (h : F ⊆ G) (i : I) :
    remnant C G i ⊆ remnant C F i := by
  rintro x ⟨hx,hn⟩
  refine ⟨hx,?_⟩
  rintro ⟨j,hj,z⟩
  exact hn ⟨j,filter_subset_filter _ h hj,z⟩

theorem finite_mass (F : Finset I) :
    μ.mass (cover C F) = ∑ i ∈ F, μ.mass (remnant C F i) := by
  induction F using Finset.induction_on_max with
  | empty =>
    rw [sum_empty,show cover C ∅ = ∅ by ext; simp [cover],μ.empty]
  | @insert a F ha ih =>
    have an : a ∉ F := fun h => lt_irrefl a (ha _ h)
    rw [show cover C (insert a F) = cover C F ∪ C a by
      ext x; simp [cover,or_comm],μ.incr,ih,sum_insert an,add_comm]
    congr 1
    · unfold remnant
      rw [filter_insert,ite_eq_right (lt_irrefl a),filter_true_of_mem ha]
    exact sum_congr rfl fun i hi => by
      unfold remnant
      rw [filter_insert,ite_eq_right (not_lt.mpr (ha i hi).le)]

end
end Exactness
