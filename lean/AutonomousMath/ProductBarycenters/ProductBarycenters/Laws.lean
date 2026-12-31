import ProductBarycenters.Base
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic

namespace Split
open Finset
/-- A finite probability law, identified by its integrals. -/
@[ext] structure Law (X : Type) where
  avg : (X → ℝ) → ℝ
  repr : ∃ (n : ℕ) (a : Fin n → X) (w : Fin n → ℝ),
    (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∀ f, avg f = ∑ i, w i * f (a i)

variable {X Y Z : Type}

def atom (x : X) : Law X where
  avg f := f x
  repr := ⟨1,fun _ => x,fun _ => 1,by simp,by simp,by simp⟩

def Law.push (μ : Law X) (f : X → Y) : Law Y where
  avg g := μ.avg (fun x => g (f x))
  repr := by
    obtain ⟨n,a,w,hw,hs,hf⟩ := μ.repr
    exact ⟨n,f ∘ a,w,hw,hs,fun g => hf (fun x => g (f x))⟩

theorem Law.mono (μ : Law X) {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : μ.avg f ≤ μ.avg g := by
  obtain ⟨_,a,w,hw,_,hf⟩ := μ.repr
  rw [hf,hf]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _) (hw _)

@[simp] theorem Law.const (μ : Law X) (r : ℝ) : μ.avg (fun _ => r) = r := by
  obtain ⟨_,_,_,_,hs,hf⟩ := μ.repr
  rw [hf,← sum_mul,hs,one_mul]

theorem Law.add (μ : Law X) (f g : X → ℝ) :
    μ.avg (fun x => f x + g x) = μ.avg f + μ.avg g := by
  obtain ⟨_,_,_,_,_,hf⟩ := μ.repr
  simp only [hf,mul_add,sum_add_distrib]

@[simp] theorem Law.push_atom (x : X) (f : X → Y) : (atom x).push f = atom (f x) := by
  ext; rfl

@[simp] theorem Law.push_const (μ : Law X) (y : Y) : μ.push (fun _ => y) = atom y := by
  ext f; exact μ.const (f y)

@[simp] theorem Law.push_id (μ : Law X) : μ.push (fun x => x) = μ := by ext; rfl

theorem Law.push_push (μ : Law X) (f : X → Y) (g : Y → Z) :
    (μ.push f).push g = μ.push (fun x => g (f x)) := by ext; rfl

theorem Law.nonempty (μ : Law X) : Nonempty X := by
  by_contra hn
  have h := μ.mono (f:=fun _ => 1) (g:=fun _ => 0) (fun x => (hn ⟨x⟩).elim)
  simp at h
  linarith
end Split
