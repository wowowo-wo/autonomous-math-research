import Bic.Families

/-! # Recovering the geodesic from singleton fibers -/
noncomputable section
open Set
namespace Bic

variable {X : Type*} [MetricSpace X] {C : Set (ℝ → X)} {x y : X} {A : ℝ → Set X}

private theorem speed_forward {p : ℝ → X} (h₁ : p 1 = y)
    (hb : ∀ t ∈ I, dist (p t) x ≤ t * dist x y ∧ dist (p t) y ≤ (1-t)*dist x y)
    (hj : ∀ z : X, Joint p (fun _ => z))
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hst : s < t) :
    dist (p s) (p t) = (t-s) * dist x y := by
  have hs' : 0 < 1-s := sub_pos.mpr (hst.trans_le ht.2)
  let r := (t-s)/(1-s)
  have hr : r ∈ I :=
    ⟨(div_pos (sub_pos.mpr hst) hs').le, (div_le_one hs').mpr (sub_le_sub ht.2 (le_refl s))⟩
  have he : r * (1-s) = t-s := div_mul_cancel₀ _ hs'.ne'
  have hm : mix s 1 r = t := by
    unfold mix
    linarith only [he]
  apply le_antisymm
  · have hi := hj (p s) s hs 1 oneI 0 zeroI 0 zeroI r hr
    change dist (p (mix s 1 r)) (p s) ≤ mix (dist (p s) (p s)) (dist (p 1) (p s)) r at hi
    rw [hm, h₁, dist_self, dist_comm y, dist_comm (p t), mix, mul_zero, zero_add] at hi
    apply hi.trans
    apply (mul_le_mul_of_nonneg_left (hb s hs).2 hr.1).trans
    rw [← mul_assoc, he]
  · have hxy := dist_triangle x (p s) y
    have hy := dist_triangle (p s) (p t) y
    rw [dist_comm x (p s)] at hxy
    linarith only [hxy, hy, (hb s hs).1, (hb t ht).2]

theorem of_singletons_mem (hC : Compatible C) (hA : Good C x y A)
    (ht : ∀ t ∈ I, (A t).Subsingleton) :
    ∃ p : ℝ → X, Geo x y p ∧ (∀ q ∈ C, Joint p q) ∧ ∀ t ∈ I, p t ∈ A t := by
  classical
  let p := fun t : ℝ => if h : t ∈ I then (hA.ne t h).choose else x
  have hp (t : ℝ) (h : t ∈ I) : p t ∈ A t := by
    dsimp only [p]
    rw [dite_eq_left h]
    exact (hA.ne t h).choose_spec
  have hj : ∀ q ∈ C, Joint p q := by
    intro q hq a ha b hb u hu v hv t ht'
    obtain ⟨z,hz,hd⟩ := hA.near q hq a ha b hb u hu v hv
      (dist (p a) (q u)) (dist (p b) (q v)) ⟨p a,hp a ha,le_rfl⟩ ⟨p b,hp b hb,le_rfl⟩ t ht'
    have hm := mix_mem ha hb ht'
    rw [ht _ hm (hp _ hm) hz]
    exact hd
  have hb (t : ℝ) (h : t ∈ I) := hA.bd t h (p t) (hp t h)
  have h₀ : p 0 = x := by
    have h := (hb 0 zeroI).1
    rw [zero_mul] at h
    exact dist_eq_zero.mp (le_antisymm h dist_nonneg)
  have h₁ : p 1 = y := by
    have h := (hb 1 oneI).2
    rw [sub_self, zero_mul] at h
    exact dist_eq_zero.mp (le_antisymm h dist_nonneg)
  refine ⟨p, ⟨h₀, h₁, ?_⟩, hj, hp⟩
  intro s hs t ht'
  have hc : ∀ z : X, Joint p (fun _ => z) := fun z => hj _ (hC.1 z)
  rcases lt_trichotomy s t with h | rfl | h
  · rw [speed_forward h₁ hb hc hs ht' h, abs_of_neg (sub_neg.mpr h), neg_sub]
  · simp
  · rw [dist_comm, speed_forward h₁ hb hc ht' hs h, abs_of_pos (sub_pos.mpr h)]

theorem of_singletons (hC : Compatible C) (hA : Good C x y A)
    (ht : ∀ t ∈ I, (A t).Subsingleton) :
    ∃ p : ℝ → X, Geo x y p ∧ ∀ q ∈ C, Joint p q := by
  obtain ⟨p, hg, hj, _⟩ := of_singletons_mem hC hA ht
  exact ⟨p, hg, hj⟩

end Bic
