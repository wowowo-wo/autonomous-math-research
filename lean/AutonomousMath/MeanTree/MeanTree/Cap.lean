import MeanTree.Selection
import MeanTree.Partition

/-! # The finite bound with a prescribed number of cells -/

namespace MeanTree
noncomputable section
open scoped Classical
open Finset

variable {X I : Type} [Fintype X] [Fintype I]
  {w : X → ℝ} {s : Kernel X} {b : ℝ} {f : X → I}
  {m : I → ℝ} {q : I → X → ℝ}

theorem fit_cells (hw : Prob w) (hs : Similar s b) {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : Finset X, C.card ≤ 2*k ∧ ∃ f : X → C,
    (∀ i, 1 ≤ 2 * (k : ℝ) * mass w f i) ∧ ∃ v : Kernel C,
    Similar v b ∧ Ultra v ∧
    loss w s (lifted f v) ≤ 96*b / ((k : ℝ)+1) + 102*(k : ℝ)*Hyp w s := by
  obtain ⟨C,f,he,hc⟩ := partition hw hs hk
  obtain ⟨v,hv,hu,hh⟩ := chosen hw hs he (fun i => i.val)
  refine ⟨C,?_,f,he,v,hv,hu,?_⟩
  · have H := sum_le_sum (s := univ) (fun i _ => he i)
    rw [← mul_sum, (mass_law hw f).total, mul_one] at H
    simp only [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one] at H
    exact_mod_cast H
  · unfold av at hh
    calc
      _ ≤ 8 * (12*b / ((k : ℝ) + 1) + 12*k*Hyp w s) + 6 * (k : ℝ) * Hyp w s := by
        linarith only [hc, hh]
      _ = _ := by ring

theorem hyp_bounds (hw : Prob w) (hs : Similar s b) : 0 ≤ Hyp w s ∧ Hyp w s ≤ b := by
  constructor
  · exact av_nn hw fun x => av_nn hw fun y => av_nn hw fun z => defect_nn s x y z
  · have h : ∀ x y z, defect s x y z ≤ b := by
      intro x y z
      exact max_le (sub_le_self _ (hs.nn x y) |>.trans
        ((min_le_left _ _).trans (hs.le x z))) ((hs.nn x y).trans (hs.le x y))
    refine (av_le hw (h := fun _ => b) fun x =>
      (av_le hw (h := fun _ => b) fun y =>
        (av_le hw (h x y)).trans_eq (av_const hw b)).trans_eq (av_const hw b)).trans_eq
      (av_const hw b)

theorem choose_size {H b : ℝ} (hp : 0 < H) (hb : H ≤ b) :
    ∃ k : ℕ, 1 ≤ k ∧ (k:ℝ) ≤ Real.sqrt (b / H) ∧
    96*b / ((k : ℝ)+1) + 102*(k : ℝ)*H ≤ 198*Real.sqrt (b*H) := by
  have b0 := hp.trans_le hb
  let t := Real.sqrt (b/H)
  let k := ⌊t⌋₊
  have h1 : 1 ≤ t := Real.one_le_sqrt.mpr
    ((one_le_div hp).mpr hb)
  have kl : (k:ℝ) ≤ t := Nat.floor_le (zero_le_one.trans h1)
  have ku : t ≤ (k:ℝ)+1 := (Nat.lt_floor_add_one _).le
  refine ⟨k, Nat.le_floor (by simpa using h1), kl, ?_⟩
  have sq : t^2 = b/H := Real.sq_sqrt (div_nonneg b0.le hp.le)
  have mul : t^2 * H = b := by rw [sq, div_mul_cancel₀ _ hp.ne']
  have eq : Real.sqrt (b*H) = t * H := by
    have aux : b * H = (t*H)^2 := by rw [← mul]; ring
    rw [aux, Real.sqrt_sq (mul_nonneg (zero_le_one.trans h1) hp.le)]
  have aux : b / ((k:ℝ) + 1) ≤ t * H := by
    apply (div_le_iff₀ (by positivity)).mpr
    rw [← mul]
    nlinarith [mul_le_mul_of_nonneg_left ku (mul_nonneg (zero_le_one.trans h1) hp.le)]
  rw [eq, mul_div_assoc]
  linarith only [aux, mul_le_mul_of_nonneg_right kl hp.le]

end
end MeanTree
