import FlowDual
import FlowProduct
import FlowCube
import FlowKR
import Mathlib.Data.Fintype.EquivFin

/-! From finite transport and selected tests to both inclusions for
simple-path flows. The distance labels are untruncated, since the scalar
estimate below is global. Only the prescribed points must lie in the box. -/
noncomputable section
namespace FlowLift
open Finset FlowCube

variable {k : ℕ} {A V E I : Type}

def cubePM (S : Finset (Cube k)) : PM S where
  d s t := dist s.val t.val
  nn _ _ := dist_nonneg
  diag _ := dist_self _
  symm _ _ := dist_comm _ _
  tri _ _ _ := dist_triangle _ _ _

def Transport (k : ℕ) (η : ℝ) (N : ℕ) : Prop :=
  ∀ P : Finset (Cube k), P.Nonempty → P.card ≤ k →
  ∃ S : Finset (Cube k), P ⊆ S ∧ S.card ≤ N ∧
    ∃ μ : Cube k → S → ℝ, (∀ x, ∑ s, μ x s = 1) ∧ (∀ x s, 0 ≤ μ x s) ∧
    (∀ p ∈ P, ∀ s : S, s.val ≠ p → μ p s = 0) ∧
    (∀ x y, estimate (cubePM S) (μ x) (μ y) ((1+η) * dist x y))

variable (G : Graph A V E)

def labelVector (e : A ≃ Fin k) (r : PM V) (v : V) : Cube k :=
  fun i => r.d v (G.label (e.symm i))

theorem label_le (e : A ≃ Fin k) (r : PM V) (v w : V) :
    dist (labelVector G e r v) (labelVector G e r w) ≤ r.d v w := by
  refine (dist_pi_le_iff (r.nn v w)).mpr fun i => ?_
  rw [Real.dist_eq]
  exact r.reverse _ _ _

theorem label_eq (e : A ≃ Fin k) (r : PM V) (a b : A) :
    dist (labelVector G e r (G.label a)) (labelVector G e r (G.label b)) =
      r.d (G.label a) (G.label b) := by
  refine le_antisymm (label_le G e r _ _) ?_
  have h := dist_le_pi_dist (labelVector G e r (G.label a)) (labelVector G e r (G.label b)) (e b)
  rw [Real.dist_eq] at h
  simpa only [labelVector, Equiv.symm_apply_apply, r.diag, sub_zero, abs_of_nonneg (r.nn _ _)] using h

variable [Fintype A] [Nonempty A] {N : ℕ}

theorem makeFactor (r : PM V) {η : ℝ} (hη : 0 < η) (ht : Transport (Fintype.card A) η N) :
    ∃ (S : Finset (Cube (Fintype.card A))) (f : Factor G S),
      S.card ≤ N ∧ (∀ a b, (cubePM S).d (f.t a) (f.t b) =
        r.d (G.label a) (G.label b)) ∧
      ∀ e, (∑ s, ∑ t, f.γ e s t * (cubePM S).d s t) ≤
        (1+η) * r.d (G.src e) (G.dst e) := by
  classical
  let x := labelVector G (Fintype.equivFin A) r
  let P := univ.image (fun a => x (G.label a))
  have ha (a : A) : x (G.label a) ∈ P := mem_image_of_mem _ (mem_univ a)
  obtain ⟨S, hPS, hn, μ, hm, hn', hf, h⟩ := ht P ⟨_, ha (Classical.arbitrary A)⟩
    (card_image_le.trans_eq card_univ)
  have : Nonempty S := ⟨⟨_, hPS (ha (Classical.arbitrary A))⟩⟩
  have p (e : E) := coupling_of_estimate (cubePM S) _ _ _
    (hm (x (G.src e))) (hm (x (G.dst e))) (hn' _) (hn' _) (h _ _)
  choose γ hγ using p
  let f : Factor G S :=
    { t := fun a => ⟨_, hPS (ha a)⟩
      μ := fun v => μ (x v)
      mass := fun v => hm _
      nonneg := fun v => hn' _
      atom := fun a s hs => hf _ (ha a) s (fun he => hs (Subtype.ext he))
      γ := γ
      nn := fun e => (hγ e).1
      row := fun e => (hγ e).2.1
      col := fun e => (hγ e).2.2.1 }
  exact ⟨S, f, hn, fun a b => label_eq G (Fintype.equivFin A) r a b,
    fun e => (hγ e).2.2.2.trans (mul_le_mul_of_nonneg_left
      (label_le G (Fintype.equivFin A) r _ _) (by linarith))⟩
