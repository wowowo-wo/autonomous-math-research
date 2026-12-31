import Light.RadialGrid
import Light.RadialScale
import Mathlib.Data.Fintype.Prod

namespace Light
variable {X : Type*} [MetricSpace X] {p q o : X} {r t : ℝ}

theorem radial_grid (g : Interpolates X) {E : Set ℝ}
    (hE : ∀ x ∈ E, ∀ y ∈ E, dist x y ≤ r) (h : Chain (dist o ⁻¹' E) r p q)
    (hr : 0 < r) (ht : 512 ≤ t) (hq : t*r/2 ≤ dist p q) :
    ∃ n m : ℕ, t * Real.log t ≤ 1440 * (n:ℝ)*m ∧
    ∃ z : Fin n × Fin m → X, (∀ b, dist p (z b) < t*r) ∧
      ∀ a b, dist (z a) (z b) ≤ 2*r → a = b := by
  obtain ⟨n,hn,hn'⟩ := scale_count ht
  let m := ⌊t/48⌋₊ + 1
  let s (k : Fin n) := 8*r*4^k.val
  have hs (k : Fin n) : 8*r ≤ s k := by
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  have ex (b : Fin n × Fin m) :
      ∃ z : X, dist p z < t*r ∧ Sample o p r (s b.1) b.2.val z := by
    have hi : (b.2.val:ℝ) ≤ ⌊t/48⌋₊ := by exact_mod_cast Nat.le_of_lt_succ b.2.isLt
    have hi' := hi.trans (Nat.floor_le (show 0 ≤ t/48 by linarith))
    obtain ⟨z,hz,hz'⟩ := sample_exists g hE h hr (hs b.1)
      (by dsimp [s]; linarith [mul_le_mul_of_nonneg_right (hn' b.1) hr.le]) hq
      (i := b.2.val) (by linarith [mul_le_mul_of_nonneg_right hi' hr.le])
    exact ⟨z, by linarith, hz'⟩
  choose z hz hz' using ex
  refine ⟨n,m,?_,z,hz,?_⟩
  · have hm : t/48 < (m:ℝ) := by simpa [m] using Nat.lt_floor_add_one (t/48)
    linarith only [mul_le_mul_of_nonneg_left hn (show 0 ≤ t by linarith),
      mul_le_mul_of_nonneg_left hm.le (Nat.cast_nonneg (α := ℝ) n)]
  · rintro ⟨a,i⟩ ⟨b,j⟩ hd
    have hab : a = b := by
      obtain ⟨_,la,ua,_⟩ := hz' (a,i)
      obtain ⟨_,lb,ub,_⟩ := hz' (b,j)
      change dist o p - 2*s a - r ≤ _ at la
      change dist o p - 2*s b - r ≤ _ at lb
      change _ ≤ dist o p - s a - r at ua
      change _ ≤ dist o p - s b - r at ub
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hsep : 4*s a ≤ s b := scale_sep hlt hr
        linarith only [hsep,hs a,hr,la,ub,hd,dist_triangle_right o (z (a,i)) (z (b,j))]
      · have hsep : 4*s b ≤ s a := scale_sep hlt hr
        linarith only [hsep,hs b,hr,lb,ua,hd,dist_triangle o (z (a,i)) (z (b,j))]
    subst b
    have hij : i = j := Fin.ext (sample_unique hr (hs a) (hz' (a,i)) (hz' (a,j)) hd)
    rw [hij]

theorem radial_packing (g : Interpolates X) {E : Set ℝ}
    (hE : ∀ x ∈ E, ∀ y ∈ E, dist x y ≤ r) (h : Chain (dist o ⁻¹' E) r p q)
    (hr : 0 < r) (ht : 512 ≤ t) (hq : t*r/2 ≤ dist p q)
    {N : ℕ} (c : Fin N → X)
    (cov : ∀ z : X, dist p z < t*r → ∃ a, dist z (c a) ≤ r) :
    t * Real.log t ≤ 1440 * N := by
  obtain ⟨n,m,hn,z,hz,hu⟩ := radial_grid g hE h hr ht hq
  choose f hf using fun b => cov (z b) (hz b)
  have inj : Function.Injective f := by
    intro a b he
    have ha := hf a
    rw [he] at ha
    exact hu a b (by linarith only [ha,hf b,dist_triangle_right (z a) (z b) (c (f b))])
  have hc := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_prod, Fintype.card_fin] at hc
  have hnm : (n:ℝ)*m ≤ N := by exact_mod_cast hc
  linarith
end Light
