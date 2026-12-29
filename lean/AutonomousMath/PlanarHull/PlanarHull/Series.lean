import PlanarHull.Coordinates
import PlanarHull.Hull
import PlanarHull.ConeSpace

/-! # Finite boxes whose rescaled side lengths tend to infinity -/


namespace PlanarHull
noncomputable section


open Filter Topology
namespace Series

variable {w : ℤ → ℕ} {x y : ℕ → ℝ}

def bounded (x : ℕ → ℝ) := ∃ R : ℝ, ∀ i, |x i| ≤ R

def rate (n : ℕ) : ℝ := (n:ℝ) + 1

theorem pos (n : ℕ) : 0 < rate n := by unfold rate; positivity

theorem large : Tendsto rate atTop atTop :=
  tendsto_atTop.2 fun r => by
    obtain ⟨n,h⟩ := exists_nat_gt r
    filter_upwards [eventually_ge_atTop n] with m hm
    exact h.le.trans ((Nat.cast_le.mpr hm).trans (le_add_of_nonneg_right (by norm_num)))

def fits (x : ℕ → ℝ) (n : ℕ) := ∀ i, |x i| ≤ rate n

theorem eventually (h : bounded x) : ∀ᶠ n in atTop, fits x n := by
  obtain ⟨R,b⟩ := h
  exact (large.eventually (eventually_ge_atTop R)).mono fun _ hn i => (b i).trans hn

open Classical in
def value (n : ℕ) (x : ℕ → ℝ) (i : Fin (n+1)) :=
  if fits x n then rate n * (rate n + x i.val) else 0

theorem valid (n : ℕ) (x : ℕ → ℝ) (i : Fin (n+1)) :
    0 ≤ value n x i ∧ value n x i ≤ ↑(2*(n+1)*(n+1) : ℕ) := by
  unfold value
  split
  · next h =>
    have b := abs_le.mp (h i.val)
    have p := pos n
    have eq : ((2*(n+1)*(n+1):ℕ):ℝ) = 2 * rate n * rate n := by
      simp [rate]
    rw [eq]
    exact ⟨mul_nonneg p.le (by linarith),by nlinarith [mul_le_mul_of_nonneg_left b.2 p.le]⟩
  exact ⟨le_rfl,Nat.cast_nonneg _⟩

def gap (n : ℕ) (x y : ℕ → ℝ) := supGap (value n) x y

theorem maps (bands : ∀ k : ℕ, 0 < k → Nonempty (Band w (k*k))) :
    ∃ F : ℕ → (ℕ → ℝ) → Hull w,
      ∀ n x y, hullDist (F n x) (F n y) = gap n x y := by
  have each (n : ℕ) : ∃ F : (ℕ → ℝ) → Hull w,
      ∀ x y, hullDist (F x) (F y) = gap n x y := by
    have h : Fintype.card (Fin (n+1)) ≤ 2*(n+1)*(n+1) := by rw [Fintype.card_fin];nlinarith
    obtain ⟨G,g⟩ := contains_box bands (value n) h (valid n)
    exact ⟨g.into,g.distance⟩
  exact ⟨fun n => (each n).choose,fun n => (each n).choose_spec⟩

theorem normalized {n : ℕ} (b : fits x n) (c : fits y n) (i : Fin (n+1)) :
    |value n x i - value n y i| / rate n = |x i.val - y i.val| := by
  unfold value
  rw [ite_eq_left b,ite_eq_left c,← mul_sub,add_sub_add_left_eq_sub,abs_mul,abs_of_pos (pos n),
    mul_div_cancel_left₀ _ (pos n).ne']

theorem upper {n : ℕ} (b : fits x n) (c : fits y n) {r : ℝ}
    (le : ∀ i, |x i - y i| ≤ r) : gap n x y / rate n ≤ r := by
  obtain ⟨i,e⟩ := supGap.max (value n) x y
  rw [gap,← e,normalized b c]
  exact le i

theorem lower {n : ℕ} (b : fits x n) (c : fits y n) (i : ℕ) (hi : i ≤ n) :
    |x i - y i| ≤ gap n x y / rate n := by
  let j := (⟨i,by omega⟩ : Fin (n+1))
  have h := div_le_div_of_nonneg_right (supGap.le (value n) x y j) (pos n).le
  rw [normalized b c] at h
  exact h

end Series

end
end PlanarHull
