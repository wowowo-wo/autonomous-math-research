import MeanTree.Draw

/-! # Averages and disintegration on a finite partition -/
namespace MeanTree
noncomputable section
open scoped Classical
open Finset

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]

def av (w : X → ℝ) (g : X → ℝ) := ∑ x, w x * g x

variable {w : X → ℝ} {g h : X → ℝ}

theorem av_eq (w : X → ℝ) (H : ∀ x, g x = h x) : av w g = av w h :=
  congrArg _ (funext H)

theorem av_le (hw : Prob w) (H : ∀ x, g x ≤ h x) : av w g ≤ av w h :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (H x) (hw.nn x)

theorem av_nn (hw : Prob w) (H : ∀ x, 0 ≤ g x) : 0 ≤ av w g :=
  sum_nonneg fun x _ => mul_nonneg (hw.nn x) (H x)

theorem av_add (w g h : X → ℝ) :
    av w (fun x => g x + h x) = av w g + av w h := by
  simp only [av, mul_add, sum_add_distrib]

theorem av_mul (w : X → ℝ) (c : ℝ) (g : X → ℝ) :
    av w (fun x => c * g x) = c * av w g := by
  simp only [av, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem av_const (hw : Prob w) (c : ℝ) : av w (fun _ => c) = c := by
  rw [av, ← sum_mul, hw.total, one_mul]

theorem av_flip (w : X → ℝ) (v : Y → ℝ) (g : X → Y → ℝ) :
    av w (fun x => av v (g x)) = av v (fun y => av w (fun x => g x y)) := by
  simp only [av, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem av_exists (hw : Prob w) (g : X → ℝ) : ∃ x, g x ≤ av w g := by
  by_contra! h
  have hp : ∃ x, 0 < w x := by
    by_contra! he
    have := sum_nonpos (s := univ) (f := w) (fun i _ => he i)
    linarith [hw.total]
  obtain ⟨x,hx⟩ := hp
  have hlt : av w (fun _ => av w g) < av w g :=
    sum_lt_sum (fun y _ => mul_le_mul_of_nonneg_left (h y).le (hw.nn y))
      ⟨x, mem_univ x, mul_lt_mul_of_pos_left (h x) hx⟩
  rw [av_const hw] at hlt
  exact (lt_irrefl _) hlt

theorem push (w : X → ℝ) (f : X → I) (g : I → ℝ) :
    av (mass w f) g = av w (fun x => g (f x)) := by
  simp only [av, mass, sum_mul]
  rw [sum_comm]
  simp

theorem mass_law (hw : Prob w) (f : X → I) : Prob (mass w f) where
  nn i := sum_nonneg fun x _ => by split <;> [exact hw.nn x; exact le_rfl]
  total := by simpa [av, hw.total] using push w f (fun _ => 1)

def condLaw (w : X → ℝ) (f : X → I) (i : I) (x : X) : ℝ :=
  (if f x = i then w x else 0) / mass w f i

variable {f : X → I}

omit [Fintype I] in
theorem cond_prob (hw : Prob w) (hm : ∀ i, 0 < mass w f i) (i : I) :
    Prob (condLaw w f i) where
  nn x := div_nonneg (by split <;> [exact hw.nn x; exact le_rfl]) (hm i).le
  total := by
    simp only [condLaw, ← sum_div]
    exact div_self (hm i).ne'

theorem disintegrate (hm : ∀ i, 0 < mass w f i) (G : I → X → ℝ) :
    av (mass w f) (fun i => av (condLaw w f i) (G i)) =
      av w (fun x => G (f x) x) := by
  simp only [av, condLaw, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (f x)]
  · simp only [↓reduceIte]
    rw [← mul_assoc, mul_div_cancel₀ _ (hm (f x)).ne']
  · intro j _ hj
    simp [hj.symm]
  · simp

theorem mixture (hm : ∀ i, 0 < mass w f i) (G : X → ℝ) :
    av (mass w f) (fun i => av (condLaw w f i) G) = av w G :=
  disintegrate hm (fun _ => G)

end
end MeanTree
