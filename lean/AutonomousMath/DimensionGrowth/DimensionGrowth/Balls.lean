import DimensionGrowth.Cover
import Mathlib.Tactic.Linarith

/-! The obstruction with actual covers, using closed balls as in the paper. -/

namespace DimensionGrowth

universe u v
variable {X : Type u} [MetricSpace X] {I : Type v}

def hits (C : I → Set X) (x : X) (s : ℝ) : Set I :=
  {i | ∃ y, y ∈ Metric.closedBall x s ∧ y ∈ C i}

/-- A cover of mesh at most D in which a closed s-ball meets at most N members.
Finiteness is explicit because ncard is zero on infinite sets. -/
def SparseCover (C : I → Set X) (s D : ℝ) (N : ℕ) : Prop :=
  (∀ x, ∃ i, x ∈ C i) ∧
  (∀ i, ∀ x ∈ C i, ∀ y ∈ C i, dist x y ≤ D) ∧
  ∀ x, (hits C x s).Finite ∧ (hits C x s).ncard ≤ N

theorem sparse_words (A : ℕ → Type u) (s : ℝ) (hs : 0 ≤ s) :
    ∃ (J : Type u) (C : J → Set (WordSpace A)), SparseCover C s (4*s) (2*⌊s⌋₊+1) := by
  obtain ⟨J,f,diam,card⟩ := partition A s hs
  let C (i : J) := {x | f x = i}
  refine ⟨J,C,fun x => ⟨f x,rfl⟩,?_,?_⟩
  · intro i x hx y hy
    exact diam x y ((show f x = i from hx).trans (show f y = i from hy).symm)
  · intro x
    have eq : hits C x s = f '' Metric.closedBall x s := rfl
    rw [eq]
    exact card x

theorem sparse_at_all_scales (s : ℝ) (hs : 0 ≤ s) :
    ∃ (J : Type) (C : J → Set Space), SparseCover C s (4*s) (2*⌊s⌋₊+1) :=
  sparse_words Alphabet s hs

/-- A single space witnesses sharpness simultaneously for all N. -/
theorem sharp_lower :
    (∀ x : Space, ∀ s : ℝ, (Metric.closedBall x s).Finite) ∧
    (∀ (N : ℕ), 1 ≤ N → ∀ s : ℝ, 0 < s → s < (↑((N+1)/2 : ℕ) : ℝ) →
      ∃ (J : Type) (C : J → Set Space), SparseCover C s (4*s) N) ∧
    (∀ (q : ℕ) (D : ℝ) (c : Space → Fin q), ¬ BoundedColoring 1 D c) := by
  refine ⟨finiteBalls,?_,noFiniteColor⟩
  intro N _ s hs lt
  have cut : ⌊s⌋₊ < (N+1)/2 := by
    exact_mod_cast (Nat.floor_le hs.le).trans_lt lt
  obtain ⟨J,C,hc,hd,hm⟩ := sparse_at_all_scales s hs.le
  exact ⟨J,C,hc,hd,fun x => ⟨(hm x).1,(hm x).2.trans (by omega)⟩⟩

def BallCover (C : I → Set X) (s D : ℝ) (N : ℕ) : Prop :=
  (∀ a, ∃ i, Metric.closedBall a s ⊆ C i) ∧
  (∀ i, ∀ x ∈ C i, ∀ y ∈ C i, dist x y ≤ D) ∧
  ∀ a, {i | a ∈ C i}.Finite ∧ {i | a ∈ C i}.ncard ≤ N

def enlarge (C : I → Set X) (s : ℝ) (i : I) : Set X :=
  {x | i ∈ hits C x s}

theorem enlarge_cover {C : I → Set X} {s D : ℝ} {N : ℕ} (h : SparseCover C s D N) :
    BallCover (enlarge C s) s (D + 2*s) N := by
  refine ⟨?_,?_,h.2.2⟩
  · intro a
    obtain ⟨i,hi⟩ := h.1 a
    exact ⟨i,fun _ hx => ⟨a,Metric.mem_closedBall_comm.mp hx,hi⟩⟩
  · rintro i x ⟨a,ha,hia⟩ y ⟨b,hb,hib⟩
    have l := Metric.mem_closedBall'.mp ha
    have r := Metric.mem_closedBall.mp hb
    linarith [dist_triangle x a y, dist_triangle a b y,h.2.1 i a hia b hib]

end DimensionGrowth
