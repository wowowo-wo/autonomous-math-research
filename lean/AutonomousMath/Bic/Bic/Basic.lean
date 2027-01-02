import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Order.Zorn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Compatible paths and ball families in hyperconvex metric spaces -/
noncomputable section
open Set
namespace Bic

def I := Set.Icc (0:ℝ) 1
def mix (a b t : ℝ) := (1-t)*a + t*b

@[simp] theorem zeroI : (0:ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
@[simp] theorem oneI : (1:ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
@[simp] theorem mix_zero (a b : ℝ) : mix a b 0 = a := by simp [mix]
@[simp] theorem mix_one (a b : ℝ) : mix a b 1 = b := by simp [mix]
@[simp] theorem mix_same (a t : ℝ) : mix a a t = a := by unfold mix; ring
theorem mix_mono {a b c d t : ℝ} (ht : t ∈ I) (ha : a ≤ c) (hb : b ≤ d) :
    mix a b t ≤ mix c d t := by
  exact add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left hb ht.1)

theorem mix_mem {a b t : ℝ} (ha : a ∈ I) (hb : b ∈ I) (ht : t ∈ I) : mix a b t ∈ I := by
  exact ⟨by simpa using mix_mono ht ha.1 hb.1, by simpa using mix_mono ht ha.2 hb.2⟩

variable {X : Type*} [MetricSpace X]

def Hyper (X : Type*) [MetricSpace X] : Prop :=
  ∀ B : Set (X × ℝ), (∀ b ∈ B, ∀ c ∈ B, dist b.1 c.1 ≤ b.2 + c.2) →
    ∃ x : X, ∀ b ∈ B, dist x b.1 ≤ b.2

def Admissible (A : Set X) : Prop :=
  ∀ x : X, (∀ c : X, ∀ r : ℝ, (∀ z ∈ A, dist z c ≤ r) → dist x c ≤ r) → x ∈ A

def Joint (p q : ℝ → X) : Prop :=
  ∀ a ∈ I, ∀ b ∈ I, ∀ u ∈ I, ∀ v ∈ I, ∀ t ∈ I,
    dist (p (mix a b t)) (q (mix u v t)) ≤ mix (dist (p a) (q u)) (dist (p b) (q v)) t

def Compatible (C : Set (ℝ → X)) : Prop :=
  (∀ x : X, (fun _ : ℝ => x) ∈ C) ∧ ∀ p ∈ C, ∀ q ∈ C, Joint p q

def Geo (x y : X) (p : ℝ → X) : Prop :=
  p 0 = x ∧ p 1 = y ∧ ∀ s ∈ I, ∀ t ∈ I, dist (p s) (p t) = |s-t| * dist x y

def Step (C : Set (ℝ → X)) : Prop :=
  ∀ x y : X, ∃ p : ℝ → X, Geo x y p ∧ ∀ q ∈ C, Joint p q

end Bic
