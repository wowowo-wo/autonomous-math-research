import PlanarHull.Box

/-! # Isometric realization with an exact distance to a grid point -/


namespace PlanarHull
noncomputable section


variable {A : Type*} {w : ℤ → ℕ} {D : ℕ} {r : A → A → ℝ}

/-- The distance in the extremal function model, expressed without needing
a separate convention for the supremum over the unbounded grid. -/
def Isometric (w : ℤ → ℕ) (r : A → A → ℝ) (F : A → Pt → ℝ) :=
  (∀ a, Extremal (dist w) (F a)) ∧
    ∀ a b, IsLUB (Set.range fun x => |F a x - F b x|) (r a b)

namespace Band
variable (B : Band w D)

theorem realize_signed (m : Metric r) (g : A → Index D → ℝ) (sl : ∀ a, SignedRamp (g a))
    (diff : ∀ a b i, |g a i-g b i| ≤ r a b)
    (tight : ∀ a b, ∃ i, |g a i-g b i| = r a b) :
    ∃ F : A → Pt → ℝ, Isometric w r F ∧
      (∀ a i, F a (B.L i) = B.u (g a) i) ∧ (∀ a i, F a (B.R i) = B.v (g a) i) ∧
      ∀ a, F a (B.x D) = g a (tip D) := by
  have bound (a b : A) (p q : Bool × Index D) :
      dist w (B.point p) (B.point q) ≤ B.label (g a) p + B.label (g b) q + r a b := by
    linarith only [B.labels_cover (sl a) p q,B.gain (diff a b) q]
  obtain ⟨F,k,le,lip⟩ := lift m B.point (fun a => B.label (g a)) bound
  have exact_pair (a : A) (i : Index D) :
      F a (B.L i) = B.u (g a) i ∧ F a (B.R i) = B.v (g a) i := by
    have u : F a (B.L i) ≤ B.u (g a) i := le a (false,i)
    have v : F a (B.R i) ≤ B.v (g a) i := le a (true,i)
    have h := (k a).1 (B.L i) (B.R i)
    rw [B.match_eq (g a)] at h
    constructor <;> linarith
  refine ⟨F,⟨k,?_⟩,fun a i => (exact_pair a i).1,fun a i => (exact_pair a i).2,?_⟩
  · intro a b
    obtain ⟨i,hi⟩ := tight a b
    apply IsGreatest.isLUB
    refine ⟨⟨B.L i,?_⟩,?_⟩
    · dsimp only
      rw [(exact_pair a i).1,(exact_pair b i).1,u,u,add_sub_add_left_eq_sub,hi]
    rintro _ ⟨x,rfl⟩
    exact lip a b x
  intro a
  have e := (exact_pair a (tip D)).1
  simpa [u,L,H,tip] using e

theorem realize (m : Metric r) (g : A → Index D → ℝ) (sl : ∀ a, Ramp (g a))
    (diff : ∀ a b i, |g a i-g b i| ≤ r a b)
    (tight : ∀ a b, ∃ i, |g a i-g b i| = r a b) :
    ∃ F : A → Pt → ℝ, Isometric w r F ∧
      (∀ a i, F a (B.L i) = B.u (g a) i) ∧ (∀ a i, F a (B.R i) = B.v (g a) i) ∧
      ∀ a, F a (B.x D) = g a (tip D) := by
  exact B.realize_signed m g (fun a => (sl a).signed) diff tight

end Band

end
end PlanarHull
