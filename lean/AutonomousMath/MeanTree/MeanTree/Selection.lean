import MeanTree.Over
import MeanTree.Clip

/-! # Combining the two error estimates -/

namespace MeanTree
noncomputable section
open scoped Classical
open Finset

variable {X I : Type} [Fintype X] [Fintype I]
  {w : X → ℝ} {s : Kernel X} {b : ℝ} {f : X → I}
  {m : I → ℝ} {q : I → X → ℝ}

theorem via_table (hw : Prob w) (s : Kernel X) (f : X → I) (a v : Kernel I) :
    loss w s (lifted f v) ≤ loss w s (lifted f a) + loss (mass w f) a v := by
  have he : loss (mass w f) a v = loss w (lifted f a) (lifted f v) := by
    change av (mass w f) (fun i => av (mass w f) (fun j => |a i j - v i j|)) = _
    simp only [push]
    rfl
  rw [he]
  unfold loss
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_add, ← sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => ?_) (hw.nn _)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (hw.nn _)

def objective [DecidableEq I] (w : X → ℝ) (s : Kernel X) (b : ℝ) (k : ℕ)
    (f : X → I) (R T : I → X) : ℝ :=
  loss w s (lifted f (table s R T)) +
  2 * (k : ℝ) * Hyp (mass w f) (sampled s b R) +
  2 * av (mass w f) (fun i => av (mass w f) fun j => over s R T i j)

variable [DecidableEq I] {k : ℕ}

theorem mean_cost (hw : Prob w) (hs : Similar s b) (hp : ∀ i, 0 < mass w f i)
    (he : ∀ i, 1 ≤ 2 * (k : ℝ) * mass w f i) :
    draw (condLaw w f) (objective w s b k f) ≤
    4 * variation w s (mass w f) (condLaw w f) + 6 * (k : ℝ) * Hyp w s := by
  have hq := cond_prob hw hp
  have hm := mass_law hw f
  have hr := replace_cost hw hs hp
  have ht := sampled_hyp hm hs hq (w := w) (mixture hp)
  have hc := over_cost hw hm he hq (mixture hp) s
  let G := fun R T => loss w s (lifted f (table s R T))
  let H := fun R => Hyp (mass w f) (sampled s b R)
  let O := fun R T => av (mass w f) (fun i => av (mass w f) fun j => over s R T i j)
  let p := law (condLaw w f)
  change av p H ≤ Hyp w s at ht
  change draw (condLaw w f) G ≤ _ at hr
  change draw (condLaw w f) O ≤ _ at hc
  have e : draw (condLaw w f) (objective w s b k f) =
      draw (condLaw w f) G + 2 * (k : ℝ) * av p H + 2 * draw (condLaw w f) O := by
    change draw (condLaw w f) (fun R T => G R T + 2 * (k : ℝ) * H R + 2 * O R T) = _
    simp only [draw, av_add, av_mul, av_const (law_prob hq)]
    rfl
  rw [e]
  linarith only [hc, hr, mul_le_mul_of_nonneg_left ht (show 0 ≤ (k : ℝ) by positivity)]

omit [DecidableEq I] in
theorem chosen (hw : Prob w) (hs : Similar s b) (he : ∀ i, 1 ≤ 2 * (k : ℝ) * mass w f i)
    (c : I → X) : ∃ v : Kernel I, Similar v b ∧ Ultra v ∧
    loss w s (lifted f v) ≤
    8 * av w (fun x => Q w s x (c (f x))) + 6 * (k : ℝ) * Hyp w s := by
  have hp : ∀ i, 0 < mass w f i := by
    intro i
    by_contra! h
    linarith [he i, mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * (k : ℝ) by positivity) h]
  have hq := law_prob (cond_prob hw hp)
  let G := objective w s b k f
  obtain ⟨R,hR⟩ := av_exists hq (fun R => av (law (condLaw w f)) (G R))
  obtain ⟨T,hT⟩ := av_exists hq (G R)
  have h := (hT.trans hR).trans (mean_cost hw hs hp he)
  obtain ⟨v,hv,hu,hv'⟩ := clip_fit (mass_law hw f) hs he R T
  refine ⟨v,hv,hu,(via_table hw s f (table s R T) v).trans ?_⟩
  change loss _ _ _ ≤ _ + 2 * av (mass w f) (fun i => av (mass w f) fun j => over s R T i j) at hv'
  unfold G objective at h
  linarith only [hv', h, variation_le hw s hp c]

end
end MeanTree
