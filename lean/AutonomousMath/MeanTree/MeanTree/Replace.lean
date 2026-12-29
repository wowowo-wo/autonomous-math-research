import MeanTree.Variation
import MeanTree.ClipSample

/-! # Cost of replacing rows and columns by cell representatives -/

namespace MeanTree
noncomputable section
open scoped Classical
open Finset

variable {X I : Type} [Fintype X] [Fintype I]
  {w : X → ℝ} {s : Kernel X} {b : ℝ} {f : X → I}
  {m : I → ℝ} {q : I → X → ℝ}

variable [DecidableEq I]

def draw (q : I → X → ℝ) (G : (I → X) → (I → X) → ℝ) : ℝ :=
  av (law q) fun R => av (law q) (G R)

theorem draw_flip {Y : Type} [Fintype Y] (p : Y → ℝ) (G : (I → X) → (I → X) → Y → ℝ) :
    draw q (fun R T => av p (G R T)) = av p (fun y => draw q fun R T => G R T y) := by
  unfold draw
  simp only [av_flip (law q) p]

theorem table_mean (hq : ∀ i, Prob (q i)) (s : Kernel X) (i j : I) (g : ℝ → ℝ) :
    draw q (fun R T => g (table s R T i j)) =
    av (q i) fun u => av (q j) fun v => g (s u v) := by
  by_cases h : i = j
  · subst j
    simp only [draw, table, ↓reduceIte]
    refine Eq.trans ?_ (marginal_one hq i (fun u => av (q i) (fun v => g (s u v))))
    exact av_eq _ fun R => marginal_one hq i (fun v => g (s (R i) v))
  · simp only [draw, table, h, ↓reduceIte, av_const (law_prob hq)]
    exact marginal_two hq h (fun u v => g (s u v))

omit [DecidableEq I] in
theorem mixed_row (hw : Prob w) (hs : Similar s b) (hm : ∀ i, 0 < mass w f i) :
    av w (fun x => av w fun y => av (condLaw w f (f x)) fun u =>
      av (condLaw w f (f y)) fun v => |s x y - s u v|) ≤
    2 * variation w s (mass w f) (condLaw w f) := by
  let p := fun x => condLaw w f (f x)
  have hp : ∀ x, Prob (p x) := fun x => cond_prob hw hm (f x)
  let D := variation w s (mass w f) (condLaw w f)
  have hD : D = av w (fun x => av (p x) fun u => Q w s x u) :=
    disintegrate hm (fun i x => av (condLaw w f i) fun u => Q w s x u)
  have hmix (G : X → ℝ) : av w (fun x => av (p x) G) = av w G :=
    (push w f (fun i => av (condLaw w f i) G)).symm.trans (mixture hm G)

  calc
    _ ≤ av w (fun x => av w fun y => av (p x) fun u =>
        av (p y) fun v => |s x y - s u y| + |s y u - s v u|) := by
      refine av_le hw fun x => av_le hw fun y => av_le (hp x) fun u => av_le (hp y) fun v => ?_
      rw [hs.symm y u, hs.symm v u]
      exact abs_sub_le _ _ _
    _ = D + D := by
      simp only [av_add, av_const (hp _)]
      congr 1
      · rw [hD]
        exact av_eq _ fun x => av_flip w (p x) (fun y u => |s x y - s u y|)
      · rw [av_flip w w, hD]
        refine av_eq _ fun y => ?_
        rw [hmix]
        exact av_flip w (p y) (fun u v => |s y u - s v u|)
    _ = _ := (two_mul D).symm

def lifted (f : X → I) (a : Kernel I) : Kernel X :=
  fun x y => a (f x) (f y)

theorem replace_cost (hw : Prob w) (hs : Similar s b) (hm : ∀ i, 0 < mass w f i) :
    draw (condLaw w f) (fun R T => loss w s (lifted f (table s R T))) ≤
    2 * variation w s (mass w f) (condLaw w f) := by
  change draw _ (fun R T => av w (fun x => av w (fun y =>
    |s x y - table s R T (f x) (f y)|))) ≤ _
  refine le_trans (le_of_eq ?_) (mixed_row hw hs hm)
  rw [draw_flip]
  refine av_eq _ fun x => ?_
  rw [draw_flip]
  exact av_eq _ fun y => table_mean (cond_prob hw hm) s (f x) (f y) (fun z => |s x y - z|)

end
end MeanTree
