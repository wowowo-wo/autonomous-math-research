import ComponentCosts.Circuit
import ComponentCosts.Rectangles
import ComponentCosts.Factor

/-! Expressing a rational linear broadcast budget by a single finite
system of equations. All coefficients and all indices are independent
of the field and of the common block parameter d. -/

namespace ComponentCosts.Budget

open Module
open scoped Classical

abbrev Variables (ι : Type) (a b : ℕ) :=
  (ι × Fin b × Fin a) ⊕ (ι × Fin a × Fin b)

abbrev Tests {ι : Type} (U : ι → Set ι) (b : ℕ) :=
  (ι × Fin b × Fin b) ⊕ ({p : ι × ι // p.2 ∈ U p.1} × Fin b × Fin b)

variable {ι : Type} {U : ι → Set ι} {a b d : ℕ}
variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]

/-- The constant one on both sides lets us use an empty sum
without adding a zero symbol to the language. -/
def product (i j : ι) (s t : Fin b) : List (Fin a) → Term (Variables ι a b)
  | [] => .one
  | l :: ls => .add (.mul (.var (.inl (i,s,l))) (.var (.inr (j,l,t)))) (product i j s t ls)

noncomputable def left (U : ι → Set ι) (a b : ℕ) :
    Tests U b → Term (Variables ι a b)
  | .inl (i,s,t) => product i i s t Finset.univ.toList
  | .inr (p,s,t) => product p.val.1 p.val.2 s t Finset.univ.toList

def right (U : ι → Set ι) (a b : ℕ) : Tests U b → Term (Variables ι a b)
  | .inl (_,s,t) => if s = t then .add .one .one else .one
  | .inr _ => .one

private theorem eval_product (v : Variables ι a b → End K E) (i j : ι) (s t : Fin b) :
    (product i j s t Finset.univ.toList).eval v =
      (∑ l : Fin a, v (.inl (i,s,l)) * v (.inr (j,l,t))) + 1 := by
  let f (l : Fin a) := v (.inl (i,s,l)) * v (.inr (j,l,t))
  have aux (l : List (Fin a)) :
      (product i j s t l).eval v = (l.map f).sum + 1 := by
    induction l with
    | nil => simp [product,Term.eval]
    | cons l ls ih => simp only [product,Term.eval,ih,List.map_cons,List.sum_cons,add_assoc,f]
  rw [aux, ← List.sum_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset]

private theorem eval_iff [FiniteDimensional K E] (v : Variables ι a b → End K E) :
    Realizes (left U a b) (right U a b) 0 v ↔
      ∀ p, (left U a b p).eval v = (right U a b p).eval v := by
  simp only [Realizes, Nat.le_zero, Submodule.finrank_eq_zero, LinearMap.range_eq_bot,
    sub_eq_zero]

theorem equations_iff (K : Type) [Field K] (U : ι → Set ι) (a b d : ℕ) :
    (∃ v : Variables ι a b → End K (Fin d → K),
        Realizes (left U a b) (right U a b) 0 v) ↔ Factors K U a b d := by
  constructor
  · rintro ⟨v,hv⟩
    let D (i : ι) := assemble (fun (s : Fin b) (l : Fin a) => v (.inl (i,s,l)))
    let C (j : ι) := assemble (fun (l : Fin a) (t : Fin b) => v (.inr (j,l,t)))
    have he := (eval_iff v).mp hv
    refine ⟨C,D,?_,?_⟩
    · intro i
      apply entries_injective
      funext s t
      rw [entries_comp,entries_id]
      have h := he (.inl (i,s,t))
      simp only [left,right,eval_product] at h
      simp only [D,C,entries_assemble]
      by_cases st : s = t
      · rw [ite_eq_left st]
        rw [ite_eq_left st] at h
        exact add_right_cancel h
      · rw [ite_eq_right st]
        rw [ite_eq_right st] at h
        exact add_right_cancel (h.trans (zero_add 1).symm)
    · intro i j hj
      apply entries_injective
      funext s t
      rw [entries_comp,entries_zero]
      have h := he (.inr (⟨(i,j),hj⟩,s,t))
      simp only [left,right,eval_product,Term.eval] at h
      simp only [D,C,entries_assemble]
      exact add_right_cancel (h.trans (zero_add 1).symm)
  · rintro ⟨C,D,diag,off⟩
    let v : Variables ι a b → End K (Fin d → K)
      | .inl (i,s,l) => entries (D i) s l
      | .inr (j,l,t) => entries (C j) l t
    refine ⟨v,(eval_iff v).mpr ?_⟩
    rintro (⟨i,s,t⟩|⟨p,s,t⟩)
    · simp only [left,right,eval_product,v]
      rw [← entries_comp,diag,entries_id]
      by_cases h : s = t <;> simp [h,Term.eval]
    · simp only [left,right,eval_product,v]
      rw [← entries_comp,off _ _ p.property,entries_zero,zero_add]
      rfl

end ComponentCosts.Budget
