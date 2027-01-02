import Bic.Rectangle

/-! # Radial prescriptions in a tight ambient space -/
open Set
noncomputable section
namespace Bic
variable {X : Type*} [MetricSpace X] {α : Type*} {i : α → X}

theorem Tight.test (ht : Tight i) (h : Hyper X) (x z : X) {r : ℝ} (hr : 0 ≤ r)
    (hc : ∀ a, dist x (i a) ≤ r + dist z (i a)) : dist z x ≤ r := by
  let B : Set (X × ℝ) := Set.range fun a => (i a,dist z (i a))
  have hp : PairwiseBalls B := by
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
    exact through le_rfl le_rfl
  have hb : ∀ b ∈ B, dist x b.1 ≤ r+b.2 := by
    rintro _ ⟨a,rfl⟩
    exact hc a
  obtain ⟨w,hw,hw'⟩ := balls_hit h hp hr hb
  rw [ht z w (fun a => hw _ ⟨a,rfl⟩)] at hw'
  exact hw'

theorem Tight.constant (ht : Tight i) (h : Hyper X) {p : ℝ → X}
    (hp : ∀ a, Joint p (fun _ => i a)) (z : X) : Joint p (fun _ => z) := by
  intro a ha b hb u hu v hv t ht'
  rw [dist_comm]
  apply ht.test h _ _ (by simpa using mix_mono ht' (dist_nonneg (x:=p a) (y:=z)) (dist_nonneg (x:=p b) (y:=z)))
  intro c
  apply (hp c _ ha _ hb _ hu _ hv _ ht').trans
  apply (mix_mono ht' (dist_triangle (p a) z (i c)) (dist_triangle (p b) z (i c))).trans
  exact le_of_eq (by unfold mix; ring)

/-- Unit ray selected on every initial segment. -/
def BasedRay (σ : X → X → ℝ → X) (o : X) (z : ℝ → X) : Prop :=
  z 0 = o ∧ (∀ a : ℝ, 0 ≤ a → ∀ b : ℝ, 0 ≤ b → dist (z a) (z b) = |a-b|) ∧
  ∀ a : ℝ, 0 ≤ a → ∀ t ∈ I, σ o (z a) t = z (t*a)

theorem BasedRay.norm {σ : X → X → ℝ → X} {z : ℝ → X} {o : X}
    (hz : BasedRay σ o z) (a : ℝ) (ha : 0 ≤ a) : dist (z a) o = a := by
  rw [← hz.1,hz.2.1 _ ha _ le_rfl,sub_zero,abs_of_nonneg ha]

namespace Rect
variable {i : Rect → X}

def Radial (i : Rect → X) (e : Bool) (σ : X → X → ℝ → X) : Prop :=
  ∀ x : Rect, ∀ t ∈ I, σ (i o) (i x) t = i (shrink e x t)

theorem Model.select (hi : Model i) (ht : Tight i) (h : Hyper X) (e : Bool) :
    ∃ σ, ExtendsBicombing ∅ σ ∧ Radial i e σ := by
  let D : Set (ℝ → X) := {p | (∃ z : X, p = fun _ => z) ∨ (∃ x, p = i ∘ shrink e x)}
  have hh (x y : Rect) : Joint (i ∘ shrink e x) (fun _ => i y) := by
    intro a ha b hb u _ v _ t hl
    simpa only [mix_same,Function.comp_apply,shrink_one] using
      hi.joint e x y a ha b hb _ oneI _ oneI t hl
  have hd : Compatible D := by
    refine ⟨fun z => Or.inl ⟨z,rfl⟩,?_⟩
    rintro _ (⟨x,rfl⟩ | ⟨x,rfl⟩) _ (⟨y,rfl⟩ | ⟨y,rfl⟩)
    · intro _ _ _ _ _ _ _ _ t _
      exact (mix_same _ t).symm.le
    · intro a ha b hb u hu v hv t hl
      rw [dist_comm x,dist_comm x,dist_comm x]
      exact ht.constant h (hh y) x _ hu _ hv _ ha _ hb _ hl
    · exact ht.constant h (hh x) y
    · exact hi.joint e x y
  obtain ⟨σ,hσ⟩ := extension h hd
  refine ⟨σ,{hσ with prescribed := fun p hp => False.elim hp},?_⟩
  intro x t hl
  simpa only [Function.comp_apply,hi.start,shrink_one] using
    hσ.prescribed (i ∘ shrink e x) (Or.inr ⟨x,rfl⟩) t hl

end Rect
end Bic
