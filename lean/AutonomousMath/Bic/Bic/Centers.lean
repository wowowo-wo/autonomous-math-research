import Bic.Cut
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # The center cut reduces the diameter bound -/
noncomputable section
open Set
namespace Bic
variable {X : Type*} [MetricSpace X] {C : Set (ℝ → X)}
  {x y : X} {A : ℝ → Set X}

def centers (U : Set X) (R : ℝ) : Set (X × ℝ) :=
  {b | b.1 ∈ U ∧ b.2 = R}

def Width (A : ℝ → Set X) (D : ℝ) : Prop :=
  ∀ t ∈ I, ∀ z ∈ A t, ∀ w ∈ A t, dist z w ≤ D

theorem halve (h : Hyper X) (hC : Compatible C) (hA : Good C x y A)
    (hmin : ∀ B, Good C x y B → B ≤ A → A ≤ B)
    {D : ℝ} (hD : Width A D) : Width A (D/2) := by
  have h₀ : 0 ≤ D/2 := by
    obtain ⟨w,hw⟩ := hA.ne _ zeroI
    exact div_nonneg (dist_nonneg.trans (hD _ zeroI _ hw _ hw)) (by norm_num)
  let B := fun t => A t ∩ {z | Holds (centers (A t) (D/2)) z}
  have ne (t : ℝ) (ht : t ∈ I) : (B t).Nonempty := by
    apply cap_family h (hA.adm _ ht) (hA.ne _ ht)
    · intro b hb c hc
      rw [hb.2,hc.2,add_halves]
      exact hD _ ht _ hb.1 _ hc.1
    · intro b hb
      exact ⟨b.1,hb.1, by rw [dist_self,hb.2]; exact h₀⟩
  have good : Good C x y B := by
    refine ⟨ne, fun t ht => adm_inter (hA.adm _ ht) _,
      fun l hl z hz => hA.bd l hl z hz.1, ?_⟩
    intro p hp a ha b hb u hu v hv r s hr hs t ht
    obtain ⟨z,⟨hz,ez⟩,dz⟩ := hr
    obtain ⟨w,⟨hw,ew⟩,dw⟩ := hs
    have hh := mix_mem ha hb ht
    apply hit_inter h (hA.adm _ hh) (ne _ hh)
      (hA.near p hp a ha b hb u hu v hv r s ⟨z,hz,dz⟩ ⟨w,hw,dw⟩ t ht)
    intro e he
    have h₁ : Caps (A a) (p u) (r+D/2) := by
      intro l hl
      rw [dist_comm]
      exact through dz (ez (l,D/2) ⟨hl,rfl⟩)
    have h₂ : Caps (A b) (p v) (s+D/2) := by
      intro l hl
      rw [dist_comm]
      exact through dw (ew (l,D/2) ⟨hl,rfl⟩)
    rw [dist_comm,he.2]
    apply (far_convex h hC hA hmin hp a ha b hb u hu v hv _ _ h₁ h₂ t ht e.1 he.1).trans
    exact le_of_eq (by unfold mix; ring)
  have eq := hmin B good (fun _ _ hz => hz.1)
  intro t ht z hz w hw
  exact (eq t hz).2 (w,D/2) ⟨hw,rfl⟩

theorem singletons (h : Hyper X) (hC : Compatible C) (hA : Good C x y A)
    (hmin : ∀ B, Good C x y B → B ≤ A → A ≤ B) :
    ∀ t ∈ I, (A t).Subsingleton := by
  let L := 2 * dist x y
  have hL : 0 ≤ L := mul_nonneg (by norm_num) dist_nonneg
  have bounds (n : ℕ) : Width A (L / ((n:ℝ)+1)) := by
    induction n with
    | zero =>
      simp only [Nat.cast_zero, zero_add, div_one]
      intro t ht z hz w hw
      apply (dist_triangle z x w).trans
      rw [dist_comm x w]
      apply (add_le_add (hA.bd t ht z hz).1 (hA.bd t ht w hw).1).trans
      unfold L
      linarith only [mul_le_mul_of_nonneg_right ht.2 (dist_nonneg (x:=x) (y:=y))]
    | succ n ih =>
      intro t ht z hz w hw
      apply (halve h hC hA hmin ih t ht z hz w hw).trans
      rw [Nat.cast_succ]
      field_simp
      nlinarith [mul_nonneg hL (Nat.cast_nonneg (α := ℝ) n)]
  intro t ht z hz w hw
  by_contra hn
  have hp := dist_pos.mpr hn
  obtain ⟨n,hn⟩ := exists_nat_gt (L / dist z w)
  have hlt := (div_lt_iff₀ hp).mp hn
  have he := (le_div_iff₀ (show 0 < (n:ℝ)+1 by positivity)).mp (bounds n t ht z hz w hw)
  linarith

end Bic
