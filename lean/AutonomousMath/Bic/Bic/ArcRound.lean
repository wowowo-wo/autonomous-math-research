import Bic.ArcRecover

/-! # Encoding a profile by its increasing list of corrected first differences -/
noncomputable section
namespace Bic.Sector.Arc
variable {m k : ℕ} {R : ℝ} {X : Type*} [MetricSpace X] {i : Sector → X} {x : X}

lemma entry_zero (hm : 0 < m) (hr : 10000*R ≤ (m:ℝ)^2)
    (hx : dist x (i o) ≤ R) (s : Family) :
    |entry i R m s x 0| ≤ (m:ℤ)^2 := by
  have h := abs_le.mp (profile_bound hm (Nat.zero_le m) s hx)
  have hp : (1:ℝ) ≤ (m:ℝ)^2 := one_le_pow₀ (by exact_mod_cast hm)
  have hn : -((m:ℤ)^2) ≤ entry i R m s x 0 := by
    apply Int.le_floor.mpr
    push_cast
    linarith only [h.1,hr,hp]
  have ht : |(entry i R m s x 0:ℝ)| ≤ (m:ℝ)^2 := by
    unfold entry
    apply abs_le.mpr
    constructor
    · exact_mod_cast hn
    · linarith only [Int.floor_le (16*profile i R m s 0 x),h.2,hr,hp]
  exact_mod_cast ht

def rise (a : ℕ → ℤ) (k : ℕ) := a (k+1)-a k+4*k

lemma entry_delta (hm : 0 < m) (hk : k < m) (hR : 0 ≤ R)
    (hr : 10000*R ≤ (m:ℝ)^2) (s : Family) :
    |entry i R m s x (k+1)-entry i R m s x k| ≤ 2*(m:ℤ) := by
  have hp : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hd : |profile i R m s (k+1) x-profile i R m s k x| ≤ (m:ℝ)/16 := by
    apply le_of_mul_le_mul_right _ (by linarith : (0:ℝ) < m)
    linarith only [profile_diff (i := i) hm hk hR s x,hr,hR]
  have ht : |(entry i R m s x (k+1):ℝ)-(entry i R m s x k:ℝ)| ≤ 2*(m:ℝ) := by
    unfold entry
    apply abs_le.mpr
    constructor
    · linarith only [Int.lt_floor_add_one (16*profile i R m s (k+1) x),
        Int.floor_le (16*profile i R m s k x),(abs_le.mp hd).1,hp]
    · linarith only [Int.lt_floor_add_one (16*profile i R m s k x),
        Int.floor_le (16*profile i R m s (k+1) x),(abs_le.mp hd).2,hp]
  exact_mod_cast ht

lemma rise_bound (hm : 0 < m) (hk : k < m) (hR : 0 ≤ R)
    (hr : 10000*R ≤ (m:ℝ)^2) (s : Family) :
    -(2*(m:ℤ)) ≤ rise (entry i R m s x) k ∧ rise (entry i R m s x) k ≤ 6*m := by
  have hh := abs_le.mp (entry_delta (i := i) (x := x) hm hk hR hr s)
  unfold rise
  omega

lemma rise_lt (hm : 0 < m) (hk : k+1 < m) (hR : 0 ≤ R)
    (hr : 10000*R ≤ (m:ℝ)^2) (s : Family) :
    rise (entry i R m s x) k < rise (entry i R m s x) (k+1) := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have hd : 32*R/(m:ℝ)^2 ≤ 1/16 := by
    rw [div_le_iff₀ (pow_pos hp 2)]; linarith
  have hh : 2*(entry i R m s x (k+1):ℝ) <
      (entry i R m s x k:ℝ)+(entry i R m s x (k+2):ℝ)+4 := by
    unfold entry
    linarith only [profile_second (i := i) hm hk hR s x,hd,
      Int.floor_le (16*profile i R m s (k+1) x),
      Int.lt_floor_add_one (16*profile i R m s k x),
      Int.lt_floor_add_one (16*profile i R m s (k+2) x)]
  have hg : 2*entry i R m s x (k+1) <
      entry i R m s x k+entry i R m s x (k+2)+4 := by exact_mod_cast hh
  unfold rise
  rw [show k+1+1=k+2 by omega]
  omega

end Bic.Sector.Arc
