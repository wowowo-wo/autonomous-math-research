import PlanarHull.Basic
import Mathlib.Order.Zorn
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # Extremal functions for a symmetric array with diagonal zero -/


namespace PlanarHull
noncomputable section


variable {Z : Type*} {d : Z → Z → ℝ} {f : Z → ℝ}

def Major (d : Z → Z → ℝ) (f : Z → ℝ) := ∀ i j, d i j ≤ f i + f j

def Extremal (d : Z → Z → ℝ) (f : Z → ℝ) :=
  Major d f ∧ ∀ x, ∀ ε : ℝ, 0 < ε → ∃ y, f x + f y < d x y + ε

theorem inf_sum {U V : Set ℝ} {t : ℝ} (u : U.Nonempty) (v : V.Nonempty)
    (h : ∀ x ∈ U, ∀ y ∈ V, t ≤ x+y) : t ≤ sInf U + sInf V := by
  rw [← sub_le_iff_le_add]
  apply le_csInf u
  intro x hx
  rw [sub_le_comm]
  exact le_csInf v fun y hy => sub_le_iff_le_add'.mpr (h x hx y hy)

theorem minimal (m : Major d f) (diag : ∀ x, d x x = 0) :
    ∃ g ≤ f, Minimal (Major d) g := by
  refine zorn_ge_nonempty₀ {g | Major d g} ?_ f m
  intro C sub chain z hz
  let S (x : Z) := (fun g : Z → ℝ => g x) '' C
  have ne (x : Z) : (S x).Nonempty := ⟨z x,z,hz,rfl⟩
  refine ⟨fun x => sInf (S x),?_,?_⟩
  · intro i j
    apply inf_sum (ne i) (ne j)
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    rcases chain.total ha hb with p|p
    · exact (show Major d b from sub hb) i j |>.trans (add_le_add (p i) le_rfl)
    · exact (show Major d a from sub ha) i j |>.trans (add_le_add le_rfl (p j))
  · intro g hg i
    refine csInf_le (show BddBelow (S i) from ⟨0,?_⟩) ⟨g,hg,rfl⟩
    rintro _ ⟨a,ha,rfl⟩
    have l := (show Major d a from sub ha) i i
    rw [diag] at l
    change 0 ≤ a i
    linarith

theorem tighten (m : Major d f) (diag : ∀ x, d x x = 0)
    (sym : ∀ x y, d x y = d y x) : ∃ g ≤ f, Extremal d g := by
  classical
  obtain ⟨g,b,q⟩ := minimal m diag
  refine ⟨g,b,q.1,?_⟩
  intro x ε he
  by_contra! gap
  let k (i : Z) := if i = x then g i - ε/2 else g i
  have le : k ≤ g := fun i => by unfold k; split <;> linarith
  have u : Major d k := by
    intro i j
    unfold k
    split_ifs with p r
    · subst i; subst j; linarith [gap x]
    · subst i; linarith [gap j]
    · subst j; linarith [gap i,sym i x]
    · exact q.1 i j
  have a := q.2 u le x
  simp only [k,↓reduceIte] at a
  linarith

end
end PlanarHull
