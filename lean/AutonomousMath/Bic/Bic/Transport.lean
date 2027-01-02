import Bic.RoughMap

/-! # Stopped paths commute with rough isometries up to uniform sublinear error -/
noncomputable section
open Set
namespace Bic.Rank

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
variable {o : X} {p : Y} {F : X → Y} {e t q L δ : ℝ} {n : ℕ}

lemma chord_bound {f : ℝ → ℝ} (h₀ : f 0 ≤ e) (h₁ : f L ≤ e)
    (ht : 0 < t) (ht' : t ≤ L) : chord f L t ≤ e := by
  unfold chord
  rw [← mul_div_assoc,← le_sub_iff_add_le',div_le_iff₀ (ht.trans_le ht')]
  linarith only [mul_le_mul_of_nonneg_left h₁ ht.le,
    mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr ht')]

namespace Radial
variable (A : Radial X o) (B : Radial Y p)

lemma tail_error (h : Rough F e) (hp : dist (F o) p ≤ e) (x : X)
    (hl : min (dist o x) (dist p (F x)) ≤ t) :
    dist (F (A.path x t)) (B.path (F x) t) ≤ 3*e := by
  have ht := (le_min dist_nonneg dist_nonneg).trans hl
  have hrad := abs_le.mp (h.radial hp x)
  rcases le_or_gt (dist o x) t with h₁|h₁
  · rw [A.stop _ _ h₁,dist_comm]
    rcases le_total (dist p (F x)) t with h₂|h₂
    · rw [B.stop _ _ h₂,dist_self]; linarith [h.nonneg]
    · rw [(B.position _ ht h₂).2]; linarith [h.nonneg]
  have hh := (min_le_iff.mp hl).resolve_left (not_le.mpr h₁)
  rw [B.stop _ _ hh]
  linarith only [h.le (A.path x t) x,(A.position _ ht h₁.le).2,hrad.1,hh]

theorem rough_tracking (h : JL Y (n+1) δ) (hd : 0 ≤ δ) (hf : Rough F e)
    (hp : dist (F o) p ≤ e) (ht : 0 < t) (hq : 0 < q) (hq' : q ≤ 1/4)
    (he : 8*(δ+4*e) ≤ t*q^exponent n) (x : X) :
    dist (F (A.path x t)) (B.path (F x) t) ≤ 1024 * (exponent n : ℝ) * t*q + 3*e := by
  let l := min (dist o x) (dist p (F x))
  rcases le_total l t with hl|hl
  · exact (A.tail_error B hf hp x hl).trans (le_add_of_nonneg_left (by positivity))
  have ha := (hf.image (A.test x)).restrict (min_le_left (dist o x) (dist p (F x)))
  have hb := ((B.test (F x)).rough_of_nonneg (show 0 ≤ 4*e by linarith [hf.nonneg])).restrict
    (min_le_right (dist o x) (dist p (F x)))
  have hh := initial_bound h hd ha hb ht hl hq hq' he
  have hc := chord_bound (f := fun r => dist (F (A.path x r)) (B.path (F x) r))
    (L := l) (e := 3*e) (by rw [A.zero,B.zero]; linarith [hf.nonneg])
    (A.tail_error B hf hp x le_rfl) ht hl
  unfold excess at hh
  simp only [Function.comp_apply] at hh
  unfold l at hc
  linarith only [hh,hc]

def Tracks (F : X → Y) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ s : ℝ, R ≤ s → ∀ x : X,
    dist (F (A.path x s)) (B.path (F x) s) ≤ ε*s

theorem tracks (h : JL Y (n+1) δ) (hd : 0 ≤ δ) (hf : Rough F e) : A.Tracks B F := by
  let D := max e (dist (F o) p)
  have hp : (0:ℝ) < exponent n := by exact_mod_cast exponent_pos n
  intro ε hε
  let q := min (1/4) (ε/(2048 * (exponent n : ℝ)))
  have hq : 0 < q := lt_min (by norm_num) (by positivity)
  have hq' : q ≤ 1/4 := min_le_left _ _
  have hq'' : q * (2048 * (exponent n : ℝ)) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨max 1 (max (8*(δ+4*D)/q^exponent n) (6*D/ε)),by positivity,?_⟩
  intro s hs x
  obtain ⟨hs₁,hs₂⟩ := max_le_iff.mp hs
  obtain ⟨hs₃,hs₄⟩ := max_le_iff.mp hs₂
  have hsp : 0 < s := by linarith only [hs₁]
  have hh := A.rough_tracking B h hd (hf.mono (show e ≤ D from le_max_left _ _))
    (le_max_right _ _) hsp hq hq' ((div_le_iff₀ (pow_pos hq _)).mp hs₃) x
  linarith only [hh,mul_le_mul_of_nonneg_right hq'' hsp.le,(div_le_iff₀ hε).mp hs₄]

end Radial
end Bic.Rank
