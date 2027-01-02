import Bic.ArcProfiles

/-! # Recover distances to the generating sector from the support data -/
noncomputable section
namespace Bic.Sector.Arc
variable {m : ℕ} {R : ℝ} {X : Type*} [MetricSpace X] {i : Sector → X}
  {x y : X}

lemma profile_test (hi : ∀ u v, dist (i u) (i v) = gauge u v)
    (hR : 0 ≤ R) (hm : 0 < m) {k : ℕ} (hk : k ≤ m) (s : Family) (y : X) (v : Sector) :
    profile i R m s k y ≤ dist y (i v)-atPoint m s k v := by
  apply profile_le hR
  intro u _
  have hl := form_le hm hk s (v.r-u.r) (v.x-u.x)
  rw [form_sub] at hl
  have ht := dist_triangle_left (i v) (i u) y
  rw [hi] at ht
  unfold gauge at ht
  unfold value atPoint
  linarith only [ht,hl]

lemma recovery (hi : ∀ u v, dist (i u) (i v) = gauge u v) (h : Hyper X) (ht : Tight i)
    (hm : 0 < m) (hr : 10000*R ≤ (m:ℝ)^2)
    (hx : dist x (i o) ≤ R)
    (he : ∀ s k, k ≤ m → profile i R m s k x ≤ profile i R m s k y + 1/8)
    (v : Sector) (hv : v.r ≤ 4*R) :
    dist x (i v) ≤ dist y (i v)+1/2 := by
  have hR := dist_nonneg.trans hx
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  have near (u : Sector) (hu : u.r ≤ 8*R) :
      gauge v u ≤ dist y (i v)+1/2 + dist x (i u) := by
    obtain ⟨s,k,hk,ha⟩ := approximation hm (v.r-u.r) (v.x-u.x)
    rw [form_sub] at ha
    have hc := profile_test hi hR hm hk s y v
    have hb := value_le (i := i) hm hk s x hu
    have hw : gauge v u/(m:ℝ)^2 ≤ 1/8 := by
      rw [div_le_iff₀ (pow_pos hp 2)]
      exact (gauge_le_max v u).trans (max_le (by linarith) (by linarith))
    unfold gauge at hw ⊢
    unfold value at hb
    unfold atPoint at hb hc
    linarith only [ha,hc,hb,hw,he s k hk]
  apply ht.test h _ _ (by positivity)
  intro u
  rw [hi]
  rcases le_total u.r (8*R) with hu|hu
  · exact near u hu
  let q := axis (8*R) (by positivity)
  have hq : q.r = 8*R := rfl
  have hh := near q hq.le
  rw [gauge_comm,gauge_of_double (by linarith : 2*v.r ≤ q.r),
    dist_far hi h ht (by linarith : 4*dist x (i o) ≤ q.r)] at hh
  rw [gauge_comm,gauge_of_double (by linarith : 2*v.r ≤ u.r),
    dist_far hi h ht (by linarith : 4*dist x (i o) ≤ u.r)]
  linarith only [hh]

def entry (i : Sector → X) (R : ℝ) (m : ℕ) (s : Family) (x : X) (k : ℕ) :=
  ⌊16*profile i R m s k x⌋

lemma indistinguishable (hi : ∀ u v, dist (i u) (i v) = gauge u v)
    (h : Hyper X) (ht : Tight i) (hm : 0 < m) (hr : 10000*R ≤ (m:ℝ)^2)
    (hx : dist x (i o) ≤ R) (hy : dist y (i o) ≤ R)
    (he : ∀ s k, k ≤ m → entry i R m s x k = entry i R m s y k) :
    dist x y ≤ 1/2 := by
  have ha (s : Family) (k : ℕ) (hk : k ≤ m) :
      |profile i R m s k x - profile i R m s k y| ≤ 1/8 := by
    have h₁ := Int.floor_le (16*profile i R m s k x)
    have h₂ := Int.floor_le (16*profile i R m s k y)
    have h₃ := Int.lt_floor_add_one (16*profile i R m s k x)
    have h₄ := Int.lt_floor_add_one (16*profile i R m s k y)
    have hh := he s k hk
    unfold entry at hh
    rw [hh] at h₁ h₃
    exact abs_le.mpr ⟨by linarith only [h₁,h₄],by linarith only [h₂,h₃]⟩
  apply dist_le_of_tests hi h ht hx hy (by norm_num)
  intro v hv
  have h₁ := recovery hi h ht hm hr hx (y := y)
    (fun s k hk => by linarith only [(abs_le.mp (ha s k hk)).2]) v hv
  have h₂ := recovery hi h ht hm hr hy (y := x)
    (fun s k hk => by linarith only [(abs_le.mp (ha s k hk)).1]) v hv
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Bic.Sector.Arc
