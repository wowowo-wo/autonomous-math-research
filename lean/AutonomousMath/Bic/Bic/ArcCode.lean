import Bic.ArcRound
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval

/-! # Exponentially many possible records in the number of samples -/
noncomputable section
open Finset
namespace Bic.Sector.Arc
variable {m k : ℕ}

lemma list_mono {a : ℕ → ℤ} (h : ∀ k, k+1 < m → a k < a (k+1))
    {j : ℕ} (hj : j ≤ k) (hk : k < m) : a j ≤ a k := by
  induction k with
  | zero => rw [Nat.eq_zero_of_le_zero hj]
  | succ k ih =>
    rcases hj.eq_or_lt with rfl|hl
    · exact le_rfl
    exact (ih (by omega) (by omega)).trans (h k hk).le

lemma list_eq {a b : ℕ → ℤ} (ha : ∀ k, k+1 < m → a k < a (k+1))
    (hb : ∀ k, k+1 < m → b k < b (k+1)) (he : (range m).image a = (range m).image b)
    (hk : k < m) : a k = b k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have h₁ : a k ∈ (range m).image b := he ▸ mem_image_of_mem a (mem_range.mpr hk)
    have h₂ : b k ∈ (range m).image a := he.symm ▸ mem_image_of_mem b (mem_range.mpr hk)
    obtain ⟨j,hj,hj'⟩ := mem_image.mp h₁
    obtain ⟨l,hl,hl'⟩ := mem_image.mp h₂
    rw [mem_range] at hj hl
    have hg : k ≤ j := by
      by_contra! hh
      have hv := list_mono ha (show j+1 ≤ k by omega) hk
      linarith only [hv,ha j (by omega),ih j hh hj,hj']
    have hf : k ≤ l := by
      by_contra! hh
      have hv := list_mono hb (show l+1 ≤ k by omega) hk
      linarith only [hv,hb l (by omega),ih l hh hl,hl']
    exact le_antisymm ((list_mono ha hf hl).trans_eq hl') ((list_mono hb hg hj).trans_eq hj')

def record (m : ℕ) (a : ℕ → ℤ) := (a 0,(range m).image (rise a))

lemma record_eq {a b : ℕ → ℤ} (ha : ∀ j, j+1 < m → rise a j < rise a (j+1))
    (hb : ∀ j, j+1 < m → rise b j < rise b (j+1))
    (he : record m a = record m b) (hk : k ≤ m) : a k = b k := by
  induction k with
  | zero => exact congrArg Prod.fst he
  | succ k ih =>
    have hh := list_eq ha hb (congrArg Prod.snd he) (show k < m by omega)
    unfold rise at hh
    linarith only [hh,ih (by omega)]

def records (m : ℕ) : Finset (ℤ × Finset ℤ) :=
  Icc (-(m:ℤ)^2) ((m:ℤ)^2) ×ˢ (Icc (-(2*(m:ℤ))) (6*m)).powerset

lemma records_card (hm : 0 < m) : (records m).card ≤ 2^(13*m) := by
  unfold records
  rw [card_product,card_powerset,Int.card_Icc,Int.card_Icc]
  have ha : (((m:ℤ)^2+1- -((m:ℤ)^2)).toNat) ≤ 2^(2*m+2) := by
    have h₁ : m^2 ≤ (2^m)^2 := Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) 2
    have h₂ : m^2 ≤ 2^(2*m) := by
      rw [mul_comm,pow_mul]; exact h₁
    rw [pow_add]
    have he : ((m:ℤ)^2+1- -((m:ℤ)^2)).toNat = 2*m^2+1 := by
      rw [show (m:ℤ)^2+1- -((m:ℤ)^2) = ((2*m^2+1:ℕ):ℤ) by push_cast; ring]
      exact Int.toNat_natCast _
    rw [he]
    have hp : 0 < (2:ℕ)^(2*m) := by positivity
    omega
  refine (Nat.mul_le_mul_right _ ha).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

variable {R : ℝ} {X : Type*} [MetricSpace X] {i : Sector → X} {x : X}

lemma record_mem (hm : 0 < m) (hr : 10000*R ≤ (m:ℝ)^2)
    (hx : dist x (i o) ≤ R) (s : Family) :
    record m (entry i R m s x) ∈ records m := by
  apply mem_product.mpr
  refine ⟨mem_Icc.mpr (abs_le.mp (entry_zero hm hr hx s)),mem_powerset.mpr ?_⟩
  intro j hj
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
  exact mem_Icc.mpr (rise_bound hm (mem_range.mp hk) (dist_nonneg.trans hx) hr s)

end Bic.Sector.Arc
