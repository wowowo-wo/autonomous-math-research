import RobustWeights.Locality
import RobustWeights.Ambient
import RobustWeights.Query

/-! # Applying the universal query lower bound to the explicit rule -/


namespace RobustWeights
noncomputable section
open Finset Equiv

open scoped Classical
namespace Query
variable {X : Type*} {d : Table X} {a : ℝ}

def sample (a : ℝ) (d : Table X) (S : Finset X) (x : X) :=
  if hx : x ∈ S then weight (induce d (Subtype.val : S → X)) a ⟨x,hx⟩ else 0

theorem sample_mem (S : Finset X) (x : X) (h : x ∈ S) :
    sample a d S x = weight (induce d (Subtype.val : S → X)) a ⟨x,h⟩ :=
  dite_eq_left h

theorem sample_sum (ha : 0 < a) (m : Metric d) (S : Finset X) (ne : S.Nonempty) :
    ∑ x ∈ S, sample a d S x = 1 := by
  let : Nonempty S := ne.to_subtype
  rw [sum_subtype S (p := fun i => i ∈ S) (fun _ => Iff.rfl)]
  refine Eq.trans (sum_congr rfl fun i _ => sample_mem S i i.property) ?_
  exact normalized (m.induced (Subtype.val : S → X)) ha

theorem sample_symm (ha : 0 < a) (m : Metric d) (S : Finset X) (p : Equiv.Perm X)
    (mem : ∀ x, p x ∈ S ↔ x ∈ S) (iso : ∀ x ∈ S, ∀ y ∈ S, d (p x) (p y) = d x y)
    (x : X) (hx : x ∈ S) : sample a d S (p x) = sample a d S x := by
  rw [sample_mem _ _ ((mem x).mpr hx),sample_mem _ _ hx]
  let f : S ≃ S := p.subtypeEquiv (fun x => (mem x).symm)
  have ms := m.induced (Subtype.val : S → X)
  exact isometry ms ms ha f (fun i j => iso i i.property j j.property) ⟨x,hx⟩

theorem sample_insert (ha : 0 < a) (m : Metric d) (S : Finset X) (i : X) (hi : i ∈ S)
    (y : X) (hy : y ∈ S) (j : X) (_hj : j ∉ S) (fy : a ≤ d i y) :
    |sample a d (insert j S) y - sample a d S y| ≤ 2*d i j/a := by
  let L := insert j S
  let f : S → L := fun x => ⟨x, mem_insert_of_mem x.property⟩
  let r : L → S := fun x => if hx : x.val ∈ S then ⟨x,hx⟩ else ⟨i,hi⟩
  have keep (x : S) : r (f x) = x := by simp [r,f,x.property]
  have added (x : L) (ne : x ≠ f (r x)) : x.val = j ∧ r x = ⟨i,hi⟩ := by
    have bad : x.val ∉ S := fun h => ne (Subtype.ext (by simp [r,f,h]))
    exact ⟨(mem_insert.mp x.property).resolve_right bad,by simp [r,bad]⟩
  have ex : Expansion (induce d (Subtype.val : L → X)) (induce d (Subtype.val : S → X))
      f r ⟨y,hy⟩ a (d i j) := by
    refine ⟨m.induced _,m.induced _,keep,fun _ _ => rfl,?_,?_⟩
    · intro x
      by_cases h : x = f (r x)
      · change d x.val (f (r x)).val ≤ _
        rw [← h,m.diag]
        exact m.nn _ _
      obtain ⟨hx,hr⟩ := added x h
      change d x.val (r x).val ≤ _
      rw [hx,hr]
      exact (m.symm _ _).le
    · intro x h
      change a ≤ d y (r x).val
      rw [(added x h).2,m.symm]
      exact fy
  rw [sample_mem _ _ (mem_insert_of_mem hy),sample_mem _ _ hy]
  exact ex.single ha fun x z hx hz => (added x hx).2.trans (added z hz).2.symm

/-- One implementation of the interface used by both lower bounds. -/
def rule (X : Type*) (ha : 0 < a) : Rule X a where
  w := sample a
  norm _ m := sample_sum ha m.1
  symm _ m := sample_symm ha m.1
  locality ε he := by
    refine ⟨ε*a/2,by positivity,?_⟩
    intro d m S i hi y hy j hj _all h fy
    exact (sample_insert ha m.1 S i hi y hy j hj fy).trans
      ((div_le_iff₀ ha).mpr (by linarith))
end Query

end
end RobustWeights
