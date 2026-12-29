import Recover.ConstructTable
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Choosing the dimensions of the grid and its blocks -/

namespace Recover.Grid

/-- The edge count used by the realization with two symbol positions per
index. The final summand includes the edges for the extra labels. -/
def edgeBudget (n h f p m : ℕ) : ℕ :=
  4 * (h * h) + 2 * h + n + h * h * f + f * (8 * p + 2 * (Nat.sqrt p + 1)^2)
    + 2 * m + 1

/-- The grid occupies a fixed fraction of the labels. One extra hub and m
extra labels fill the gap left by rounding the side length down. -/
structure Dimensions (n K S h f p m : ℕ) : Prop where
  side : 1 ≤ h
  blocks : 2 ≤ f
  choices : 2 ≤ p
  size : Fintype.card (Label h f p) + (1 + m) = n
  certificates : 18 * (Fintype.card (Label h f p) * f + f * p ^ 2 +
    Fintype.card (Label h f p)) + 2 * n + 2 * m + m * m ≤ S
  edges : edgeBudget n h f p m ≤ K
  work : min ((n : ℝ)^2) (Real.sqrt ((n : ℝ) * K * S)) ≤
    100000 * ((h : ℝ) * h * f * (p - 1 : ℝ) / 6)

variable {n K S h f p m : ℕ}

private theorem choose_blocks (hn : 256 ≤ n) (lower : 256 * n ≤ K)
    (upper : K ≤ n^2) :
    ∃ f, 2 ≤ f ∧ 128 * f ≤ n ∧ 128 * (n * f) ≤ K ∧ K ≤ 256 * (n * f) := by
  let f := K / (128 * n)
  have pos : 0 < 128 * n := by omega
  have hf : 2 ≤ f := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have lo : 128 * (n * f) ≤ K := by
    rw [← Nat.mul_assoc, Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  have hi := Nat.lt_mul_div_succ K pos
  change K < 128 * n * (f + 1) at hi
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc] at hi
  have nf : n ≤ n * f := Nat.le_mul_of_pos_right n (by omega)
  refine ⟨f, hf, ?_, lo, by omega⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n by omega)
  rw [Nat.mul_left_comm, ← pow_two]
  exact lo.trans upper

private theorem choose_choices (hn : 256 ≤ n) (hf : 2 ≤ f)
    (space : 128 * f ≤ n) (room : 128 * (n * f) ≤ S) :
    ∃ p, 2 ≤ p ∧ 16 * (f * p) ≤ n ∧ 128 * (f * p^2) ≤ S ∧
      (n ≤ 32 * (f * p) ∨ S ≤ 512 * (f * p^2)) := by
  let a := n / (16 * f)
  let b := Nat.sqrt (S / (128 * f))
  let p := min a b
  have fa : 0 < 16 * f := by omega
  have fb : 0 < 128 * f := by omega
  have ha : 2 ≤ a := (Nat.le_div_iff_mul_le fa).mpr (by omega)
  have hb : 2 ≤ b := by
    apply Nat.le_sqrt.mpr
    apply (Nat.le_div_iff_mul_le fb).mpr
    have := Nat.mul_le_mul_right f hn
    omega
  have hp : 2 ≤ p := le_min ha hb
  have fit := (Nat.le_div_iff_mul_le fa).mp (show p ≤ a from min_le_left _ _)
  have cap := (Nat.le_div_iff_mul_le fb).mp (Nat.le_sqrt.mp
    (show p ≤ b from min_le_right _ _))
  rw [Nat.mul_comm p, Nat.mul_assoc] at fit
  rw [Nat.mul_comm (p * p), Nat.mul_assoc, ← pow_two] at cap
  refine ⟨p, hp, fit, cap, ?_⟩
  rcases min_choice a b with ha' | hb'
  · left
    have eq : p = a := ha'
    have hi := Nat.lt_mul_div_succ n fa
    change n < 16 * f * (a + 1) at hi
    rw [← eq, Nat.mul_add, Nat.mul_one, Nat.mul_assoc] at hi
    have := Nat.le_mul_of_pos_right f (show 0 < p by omega)
    omega
  · right
    have eq : p = b := hb'
    have hi : S / (128 * f) < (p + 1)^2 := by
      rw [eq]
      exact Nat.lt_succ_sqrt' _
    have hi' := (Nat.div_lt_iff_lt_mul fb).mp hi
    calc
      S ≤ (p + 1)^2 * (128 * f) := hi'.le
      _ ≤ (2 * p)^2 * (128 * f) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2)
      _ = 512 * (f * p^2) := by ring

private theorem choose_side (hn : 256 ≤ n) (hp : 2 ≤ p) (fit : 16 * (f * p) ≤ n) :
    ∃ h m, 1 ≤ h ∧ n ≤ 16 * (h * h) ∧ m ≤ 4 * h ∧
      Fintype.card (Label h f p) + (1 + m) = n := by
  let r := n - 2 - f * (2 * p + 1)
  have fp := Nat.le_mul_of_pos_right f (show 0 < p by omega)
  have exp : f * (2 * p + 1) = 2 * (f * p) + f := by ring
  have hr : 4 ≤ r := by unfold r; omega
  have hs : 2 ≤ r.sqrt := Nat.le_sqrt.mpr hr
  let h := r.sqrt - 1
  let m := r - (h+1)^2
  have hh : 1 ≤ h := by unfold h; omega
  have hsq : (h+1)^2 ≤ r := by
    rw [pow_two, show h + 1 = r.sqrt by unfold h; omega]
    exact Nat.sqrt_le _
  have lt : r < (h+2)^2 := by
    rw [show h + 2 = r.sqrt.succ by unfold h; omega]
    exact Nat.lt_succ_sqrt' _
  have a : (h+1)^2 = h*h+2*h+1 := by ring
  have b : (h+2)^2 = h*h+4*h+4 := by ring
  have hle := Nat.le_mul_of_pos_right h hh
  have size : Fintype.card (Label h f p) + (1 + m) = n := by
    rw [card_label]
    unfold m
    unfold r at *
    omega
  refine ⟨h, m, hh, ?_, ?_, size⟩
  · unfold r at *
    omega
  · unfold m
    omega

private theorem work_bound (hi : K ≤ 256 * (n * f)) (hp : 2 ≤ p)
    (area : n ≤ 16 * (h * h))
    (scale : n ≤ 32 * (f * p) ∨ S ≤ 512 * (f * p^2)) :
    min ((n : ℝ)^2) (Real.sqrt ((n : ℝ) * K * S)) ≤
      100000 * ((h : ℝ) * h * f * (p - 1 : ℝ) / 6) := by
  have lim : min ((n : ℝ)^2) (Real.sqrt ((n : ℝ) * K * S)) ≤
      512 * ((n : ℝ) * f * p) := by
    rcases scale with dense | sparse
    · apply (min_le_left _ _).trans
      have : n^2 ≤ 512 * (n * f * p) := by
        rw [pow_two, Nat.mul_assoc n f, Nat.mul_left_comm 512]
        exact Nat.mul_le_mul_left n (by omega)
      exact_mod_cast this
    · apply (min_le_right _ _).trans
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      have sq : n * K * S ≤ (512 * (n * f * p))^2 := by
        calc
          _ ≤ n * (256 * (n * f)) * (512 * (f * p^2)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hi) sparse
          _ = 131072 * (n * f * p)^2 := by ring
          _ ≤ 512^2 * (n * f * p)^2 := Nat.mul_le_mul_right _ (by decide)
          _ = _ := by ring
      exact_mod_cast sq
  have harea : (n : ℝ) ≤ 16 * ((h : ℝ) * h) := by exact_mod_cast area
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have a := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right harea
    (Nat.cast_nonneg (α := ℝ) f)) (Nat.cast_nonneg (α := ℝ) p)
  have b := mul_le_mul_of_nonneg_left (show (p : ℝ) ≤ 2 * (p - 1) by linarith)
    (show (0 : ℝ) ≤ (h : ℝ) * h * f by positivity)
  have c : (0 : ℝ) ≤ (h : ℝ) * h * f * (p - 1 : ℝ) :=
    mul_nonneg (by positivity) (by linarith)
  linarith only [lim,a,b,c]

/-- The two coordinates of a block index may use an alphabet of size
sqrt(p)+1 rounded down. Its square is large enough and at most four times p. -/
theorem symbols (hp : 2 ≤ p) : p ≤ (Nat.sqrt p + 1)^2 ∧ (Nat.sqrt p + 1)^2 ≤ 4 * p := by
  have root : 1 ≤ Nat.sqrt p := Nat.le_sqrt.mpr (by omega)
  refine ⟨(Nat.lt_succ_sqrt' p).le, ?_⟩
  calc
    _ ≤ (2 * Nat.sqrt p)^2 := Nat.pow_le_pow_left (by omega) 2
    _ = 4 * (Nat.sqrt p * Nat.sqrt p) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 4 (Nat.sqrt_le p)

/-- A single choice of the block count works on both sides of the
quadratic threshold. The two possible bounds on the block size give
the two terms in the minimum. -/
theorem dimensions (hn : 256 ≤ n) (floor : 256 * n ≤ K)
    (ks : K ≤ S) (cap : S ≤ n^2) : ∃ h f p m, Dimensions n K S h f p m := by
  obtain ⟨f, hf, space, lo, hi⟩ := choose_blocks hn floor (ks.trans cap)
  obtain ⟨p,hp,fit,room,scale⟩ := choose_choices hn hf space (lo.trans ks)
  obtain ⟨h,m,hh,area,hm,size⟩ := choose_side hn hp fit
  refine ⟨h, f, p, m, hh, hf, hp, size, ?_, ?_, work_bound hi hp area scale⟩
  · have aux := Nat.mul_le_mul_right f
      (show Fintype.card (Label h f p) ≤ n by omega)
    have sq := Nat.mul_le_mul hm hm
    rw [show 4*h*(4*h) = 16*(h*h) by ring] at sq
    have hh' := size
    rw [card_label] at hh'
    omega
  · rw [card_label] at size
    have b1 := Nat.mul_le_mul_right f (show h * h ≤ n by omega)
    have b2 := Nat.mul_le_mul_left f
      (show 8 * p + 2 * (Nat.sqrt p + 1)^2 ≤ 16 * p by
        have := (symbols hp).2
        omega)
    rw [Nat.mul_left_comm f 16] at b2
    unfold edgeBudget
    omega

end Recover.Grid
