import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Rips
open Classical Finset
variable {X J : Type}

private theorem split_image (V P B : Finset X) (g f h : X → X)
    (e : ∀ x ∈ P, g x = f x) (d : ∀ x ∈ B, g x = h x) :
    (V ∩ (P ∪ B)).image g = (V ∩ P).image f ∪ (V ∩ B).image h := by
  rw [inter_union_distrib_left,image_union]
  exact congrArg₂ (· ∪ ·) (image_congr fun x hx => e x (mem_inter.mp hx).2)
    (image_congr fun x hx => d x (mem_inter.mp hx).2)

private theorem parent_count (V P B : Finset X) (g : X → X) (c : X)
    (hp : ∀ x ∈ P, g x = c) (hb : ∀ x ∈ B, g x ≠ c) :
    ((V ∩ (P ∪ B)).image g).card =
      (if (V ∩ P).Nonempty then (1:ℕ) else 0) + ((V ∩ B).image g).card := by
  rw [inter_union_distrib_left,image_union,card_union_of_disjoint]
  · congr 1
    split
    · rename_i e
      have eq : (V ∩ P).image g = {c} := by
        ext y
        rw [mem_image,mem_singleton]
        constructor
        · rintro ⟨x,hx,rfl⟩
          exact hp x (mem_inter.mp hx).2
        · rintro rfl
          exact ⟨e.choose,e.choose_spec,hp _ (mem_inter.mp e.choose_spec).2⟩
      rw [eq,card_singleton]
    · rename_i e
      simp [not_nonempty_iff_eq_empty.mp e]
  · apply disjoint_left.mpr
    intro y hy hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨z,hz,h⟩ := mem_image.mp hz
    exact hb z (mem_inter.mp hz).2 (h.trans (hp x (mem_inter.mp hx).2))

theorem family [Fintype X] [MetricSpace X] (T : Finset J) (U : J → Finset X) (w z b : J → ℝ)
    (hw : ∀ j ∈ T, 0 ≤ w j) (hz : ∀ j ∈ T, 1 ≤ z j) (hb : ∀ j ∈ T, 1 ≤ b j)
    (g : X → X) (D : ℝ)
    (hchoose : ∀ P : Finset X, P.Nonempty → ∀ a : J → ℝ, (∀ j ∈ T, 0 ≤ a j) →
      ∃ f : X → X, (∀ x ∈ P, f x ∈ P ∧ dist x (f x) ≤ D) ∧
        (∑ j ∈ T, a j*z j ^ ((U j ∩ P).image f).card) ≤
          ∑ j ∈ T, a j*b j ^ (if (U j ∩ P).Nonempty then (1:ℕ) else 0)) :
    ∃ f : X → X, (∀ x, g (f x) = g x ∧ dist x (f x) ≤ D) ∧
      (∑ j ∈ T, w j*z j ^ ((U j).image f).card) ≤
        ∑ j ∈ T, w j*b j ^ ((U j).image g).card := by
  suffices aux : ∀ A : Finset X, ∀ a : J → ℝ, (∀ j ∈ T, 0 ≤ a j) →
      ∃ f : X → X, (∀ x ∈ A, g (f x) = g x ∧ dist x (f x) ≤ D) ∧
        (∑ j ∈ T, a j*z j ^ ((U j ∩ A).image f).card) ≤
          ∑ j ∈ T, a j*b j ^ ((U j ∩ A).image g).card by
    simpa using aux univ w hw
  intro A
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    intro a ha
    rcases A.eq_empty_or_nonempty with e | ⟨x,hx⟩
    · exact ⟨id,by simp [e],by simp [e]⟩
    let P := A.filter fun y => g y = g x
    let B := A.filter fun y => g y ≠ g x
    have ep (y) (hy : y ∈ P) : g y = g x := (mem_filter.mp hy).2
    have eb (y) (hy : y ∈ B) : g y ≠ g x := (mem_filter.mp hy).2
    have px : x ∈ P := mem_filter.mpr ⟨hx,rfl⟩
    have sub : B ⊂ A := ⟨filter_subset _ _,fun h => eb x (h hx) rfl⟩
    have eq : A = P ∪ B := by ext y; simp [P,B]; tauto
    let k := fun j => if (U j ∩ P).Nonempty then (1:ℕ) else 0
    obtain ⟨h,hh,ch⟩ := ih B sub (fun j => a j*b j^k j) (fun j hj =>
      mul_nonneg (ha j hj) (pow_nonneg (zero_le_one.trans (hb j hj)) _))
    let n := fun j => ((U j ∩ B).image h).card
    obtain ⟨f,hf,cf⟩ := hchoose P ⟨x,px⟩ (fun j => a j*z j^n j) (fun j hj =>
      mul_nonneg (ha j hj) (pow_nonneg (zero_le_one.trans (hz j hj)) _))
    let F := fun y => if y ∈ P then f y else h y
    have fp (y) (hy : y ∈ P) : F y = f y := ite_eq_left hy
    have fb (y) (hy : y ∈ B) : F y = h y := ite_eq_right fun e => eb y hy (ep y e)
    rw [eq]
    refine ⟨F,?_,?_⟩
    · intro y hy
      rcases mem_union.mp hy with e|e
      · rw [fp y e]
        exact ⟨(ep _ (hf y e).1).trans (ep y e).symm,(hf y e).2⟩
      · rw [fb y e]; exact hh y e
    refine le_trans ?_ (cf.trans (le_trans ?_ (ch.trans ?_)))
    · apply sum_le_sum
      intro j hj
      rw [split_image _ _ _ F f h fp fb,mul_assoc,← pow_add]
      apply mul_le_mul_of_nonneg_left _ (ha j hj)
      apply pow_le_pow_right₀ (hz j hj)
      rw [Nat.add_comm]
      exact card_union_le _ _
    · apply sum_le_sum
      intro j _
      dsimp [n]
      exact le_of_eq (mul_right_comm _ _ _)
    · apply sum_le_sum
      intro j _
      rw [parent_count _ _ _ g _ ep eb,pow_add,mul_assoc]

end Rips
