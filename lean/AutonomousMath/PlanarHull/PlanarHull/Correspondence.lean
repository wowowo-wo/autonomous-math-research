import PlanarHull.Finite
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.Instances.Real.Lemmas

/-! # Comparing bounded metric spaces by correspondences -/


namespace PlanarHull
noncomputable section


namespace Compare

variable {A B C : Type*} {r : A → A → ℝ} {s : B → B → ℝ} {t ε : ℝ}

/-- Admissible upper bounds on half the distortion. -/
def costs (r : A → A → ℝ) (s : B → B → ℝ) : Set ℝ :=
  {c | 0 ≤ c ∧ ∃ R : A → B → Prop, (∀ a, ∃ b, R a b) ∧ (∀ b, ∃ a, R a b) ∧
    ∀ a b x y, R a x → R b y → |r a b - s x y| ≤ 2*c}

def gh (r : A → A → ℝ) (s : B → B → ℝ) := sInf (costs r s)

theorem full [Nonempty A] [Nonempty B] (m : Metric r) (h : Metric s) (ht : 0 ≤ t)
    (a : ∀ x y, r x y ≤ 2*t) (b : ∀ x y, s x y ≤ 2*t) : t ∈ costs r s := by
  refine ⟨ht,fun _ _ => True,fun _ => ⟨Classical.arbitrary _,trivial⟩,
    fun _ => ⟨Classical.arbitrary _,trivial⟩,?_⟩
  intro x y u v _ _
  rw [abs_le]
  constructor <;> linarith [m.nonneg x y,h.nonneg u v,a x y,b u v]

theorem upper (h : t ∈ costs r s) : gh r s ≤ t :=
  csInf_le (show BddBelow (costs r s) from ⟨0,fun _ ha => ha.1⟩) h

theorem lower {n : ℕ} [Fintype C] (h : t ∈ costs r s) (large : Fintype.card C < n)
    (p : Fin n → A) (apart : ∀ i j, i ≠ j → r (p i) (p j) = 2*t)
    (paint : B → C) (small : ∀ x y, paint x = paint y → s x y ≤ ε*t) :
    (1-ε/2)*t ≤ gh r s := by
  apply le_csInf (show (costs r s).Nonempty from ⟨t,h⟩)
  rintro d ⟨_,R,left,_,distortion⟩
  let f := fun i => (left (p i)).choose
  have fail : ¬Function.Injective (fun i => paint (f i)) := by
    intro inj
    have le := Fintype.card_le_of_injective _ inj
    rw [Fintype.card_fin] at le
    omega
  unfold Function.Injective at fail
  push Not at fail
  obtain ⟨i,j,e,ne⟩ := fail
  have dd := (abs_le.mp (distortion (p i) (p j) (f i) (f j)
    (left (p i)).choose_spec (left (p j)).choose_spec)).2
  rw [apart i j ne] at dd
  linarith [small (f i) (f j) e]

def ball (r : A → A → ℝ) (a : A) (n : ℕ) := {x : A // r x a ≤ n}

def inside (r : A → A → ℝ) (a : A) (n : ℕ) (x y : ball r a n) := r x.val y.val

theorem inhabited (m : Metric r) (a : A) (n : ℕ) : Nonempty (ball r a n) :=
  ⟨⟨a,by rw [m.diag]; exact Nat.cast_nonneg _⟩⟩

theorem metric (m : Metric r) (a : A) (n : ℕ) : Metric (inside r a n) :=
  ⟨fun _ => m.diag _,fun _ _ => m.sym _ _,fun _ _ _ => m.tri ..⟩

theorem diameter (m : Metric r) (a : A) (n : ℕ) (x y : ball r a n) :
    inside r a n x y ≤ 2*(n:ℝ) := by
  unfold inside
  linarith [m.tri x.val a y.val,m.sym a y.val,x.property,y.property]

end Compare

end
end PlanarHull
