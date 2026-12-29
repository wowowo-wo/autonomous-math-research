import IntervalLink.Words
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! # A metric from integer displacements with a budget at each scale -/
namespace IntervalLink.Word
variable {L d M : ℕ} {x y v : Word L d M}
abbrev Coeff (L d : ℕ) := Fin L → Fin (2*d) → ℤ
def side (x : Word L d M) (l : Fin L) : ℤ := if (x.key l).val < d then 0 else 1

/-- Four linear constraints for the difference of two words. -/
structure Diff (a : Fin (2*d) → ℕ) (x y : Word L d M) (z : Coeff L d) : Prop where
  sign : ∀ l, y.side l - x.side l = ∑ s, z l s
  key : ∀ l, (y.key l : ℤ) - x.key l = ∑ s, z l s * ((s.val : ℤ) + 1)
  off : ∀ l, (y.off l : ℤ) - x.off l = ∑ s, z l s * (a s : ℤ)
  bit : ∀ s, (y.bit s : ℤ) - x.bit s = ∑ l, z l s

variable {a : Fin (2*d) → ℕ} {z w : Coeff L d}

theorem Diff.zero (a : Fin (2*d) → ℕ) (x : Word L d M) : Diff a x x 0 :=
  ⟨by simp, by simp, by simp, by simp⟩

theorem Diff.flip (h : Diff a x y z) : Diff a y x (-z) := by
  constructor <;> intro i <;> simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  · rw [← h.sign]; ring
  · rw [← h.key]; ring
  · rw [← h.off]; ring
  · rw [← h.bit]; ring

theorem Diff.add (h : Diff a x y z) (g : Diff a y v w) : Diff a x v (z+w) := by
  constructor <;> intro i <;> simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  · rw [← h.sign, ← g.sign]; ring
  · rw [← h.key, ← g.key]; ring
  · rw [← h.off, ← g.off]; ring
  · rw [← h.bit, ← g.bit]; ring

def bill (p : Fin L → Fin (2*d) → ℕ) (z : Coeff L d) (l : Fin L) : ℕ :=
  ∑ s, (z l s).natAbs * p l s

def Fits (p : Fin L → Fin (2*d) → ℕ) (a : Fin (2*d) → ℕ)
    (x y : Word L d M) (r : ℕ) : Prop :=
  ∃ z : Coeff L d, Diff a x y z ∧ ∀ l, bill p z l ≤ r

variable {p : Fin L → Fin (2*d) → ℕ} {r t : ℕ}

theorem Fits.flip (h : Fits p a x y r) : Fits p a y x r := by
  obtain ⟨z,f,h⟩ := h
  exact ⟨-z,f.flip,by simpa [bill] using h⟩

theorem Fits.add (h : Fits p a x y r) (g : Fits p a y v t) : Fits p a x v (r+t) := by
  obtain ⟨z,f,h⟩ := h
  obtain ⟨w,k,g⟩ := g
  refine ⟨z+w,f.add k, fun l => le_trans ?_ (Nat.add_le_add (h l) (g l))⟩
  unfold bill
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← add_mul]
  exact Nat.mul_le_mul_right _ (Int.natAbs_add_le _ _)

theorem Fits.eq (h : Fits p a x y 0) (hp : ∀ i j, 0 < p i j) : x = y := by
  obtain ⟨z,f,h⟩ := h
  have ez (l s) : z l s = 0 := by
    have e : (z l s).natAbs * p l s ≤ 0 :=
      (Finset.single_le_sum (f := fun j => (z l j).natAbs * p l j)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)).trans (h l)
    exact Int.natAbs_eq_zero.mp ((Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero e)).resolve_right
      (hp l s).ne')
  apply ext <;> intro i
  · have := f.key i
    simp only [ez,zero_mul,Finset.sum_const_zero] at this
    omega
  · have := f.off i
    simp only [ez,zero_mul,Finset.sum_const_zero] at this
    omega
  · have := f.bit i
    simp only [ez,Finset.sum_const_zero] at this
    omega

variable (R : ℕ) (p : Fin L → Fin (2*d) → ℕ) (a : Fin (2*d) → ℕ)
theorem hasCost (x y : Word L d M) : ∃ r, R ≤ r ∨ Fits p a x y r := ⟨R,.inl le_rfl⟩

noncomputable section
open scoped Classical
def cost (x y : Word L d M) : ℕ := Nat.find (hasCost R p a x y)
def dist (x y : Word L d M) : ℝ := cost R p a x y

variable {R p a}
theorem cost_le (h : R ≤ r ∨ Fits p a x y r) : cost R p a x y ≤ r :=
  Nat.find_min' _ h
theorem cost_spec (R : ℕ) (p : Fin L → Fin (2*d) → ℕ) (a : Fin (2*d) → ℕ)
    (x y : Word L d M) : R ≤ cost R p a x y ∨ Fits p a x y (cost R p a x y) :=
  Nat.find_spec (hasCost R p a x y)

theorem cost_flip : cost R p a y x ≤ cost R p a x y :=
  cost_le ((cost_spec R p a x y).imp_right Fits.flip)

theorem dist_metric (hR : 0 < R) (hp : ∀ i j, 0 < p i j) :
    Metric (dist R p a : Word L d M → _ → _) := by
  constructor
  · intro x y; exact Nat.cast_nonneg _
  · intro x
    have e : cost R p a x x ≤ 0 :=
      cost_le (.inr ⟨0,Diff.zero a x, by simp [bill]⟩)
    simp [dist,Nat.eq_zero_of_le_zero e]
  · intro x y e
    have h : 0 < cost R p a x y := by
      by_contra! he
      have g := cost_spec R p a x y
      rw [Nat.eq_zero_of_le_zero he] at g
      exact e ((g.resolve_left (not_le.mpr hR)).eq hp)
    unfold dist
    exact_mod_cast h
  · intro x y
    unfold dist
    exact_mod_cast le_antisymm cost_flip cost_flip
  · intro x y z
    have h : cost R p a x z ≤ cost R p a x y + cost R p a y z := by
      apply cost_le
      rcases cost_spec R p a x y with h|h
      · exact .inl (by omega)
      rcases cost_spec R p a y z with g|g
      · exact .inl (by omega)
      exact .inr (h.add g)
    unfold dist
    exact_mod_cast h
end
end IntervalLink.Word
