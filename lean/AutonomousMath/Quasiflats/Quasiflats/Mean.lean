import Quasiflats.Displacement
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Logic.Equiv.Fin.Rotate

/-! # Averaging a periodic map along finitely many lattice directions -/

namespace Quasiflats.Action
noncomputable section
open Finset

variable {n : ℕ} {X : Type*} (A : Action n X) {q M : ℕ} {F : L n → X}

/-- Average the values at the first `M` points of an arithmetic progression. -/
def meanAlong (F : L n → X) (v : L n) (hM : 0 < M) (u : L n) : X :=
  A.bar M hM (fun i => F (u + i.val • v))

theorem mean_period (p : A.Period q F) (v : L n) (hM : 0 < M) :
    A.Period q (A.meanAlong F v hM) := by
  intro u t
  unfold meanAlong
  rw [← A.equiv]
  congr 1
  funext i
  rw [add_right_comm, p]

theorem mean_cost (v : L n) (hM : 0 < M) {w : L n} {R : ℝ} (c : A.Cost F w R) :
    A.Cost (A.meanAlong F v hM) w R := by
  intro u
  apply (mul_le_mul_iff_right₀ (show 0 < (M : ℝ) from Nat.cast_pos.mpr hM)).mp
  unfold meanAlong
  refine (A.lip _ _ _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin M, R := by
      apply sum_le_sum
      intro i _
      rw [add_right_comm u w]
      exact c _
    _ = (M : ℝ) * R := by simp [nsmul_eq_mul]

/-- Cyclically matching the two progressions leaves only their endpoints unpaired. -/
theorem mean_endpoints (F : L n → X) (v : L n) (hM : 0 < M) (u : L n) :
    (M : ℝ) * A.d (A.meanAlong F v hM u) (A.meanAlong F v hM (u + v)) ≤
      A.d (F u) (F (u + M • v)) := by
  cases M with
  | zero => omega
  | succ k =>
    let f (i : Fin (k + 1)) := F (u + i.val • v)
    let g (i : Fin (k + 1)) := F (u + v + i.val • v)
    change ((k + 1 : ℕ) : ℝ) * A.d (A.bar _ hM f) (A.bar _ hM g) ≤ _
    rw [← A.perm _ hM (finRotate (k + 1)) f]
    refine (A.lip _ _ _ _).trans_eq ?_
    rw [sum_eq_single_of_mem (Fin.last k) (mem_univ _)]
    · simp only [Function.comp_apply, f, g, finRotate_last, Fin.val_zero, zero_smul,
        add_zero, Fin.val_last, succ_nsmul]
      rw [add_right_comm u v, add_assoc]
    rintro ⟨i, hi⟩ _ ne
    have hi' : i < k := by
      have hne : i ≠ k := fun h => ne (Fin.ext h)
      omega
    simp only [Function.comp_apply, f, g, finRotate_of_lt hi', succ_nsmul]
    rw [add_right_comm u v, add_assoc, A.diag]

private def quotient (q : ℕ) (u : L n) : L n := fun i => u i / q

private def representative (a : Fin n → Fin q) : L n := fun i => (a i).val

private theorem decompose (hq : 0 < q) (u : L n) :
    ∃ a : Fin n → Fin q, u = representative a + q • quotient q u := by
  have nn (i) : 0 ≤ u i % (q : ℤ) := Int.emod_nonneg _ (by omega)
  have lt (i) : (u i % (q : ℤ)).toNat < q := by
    have := Int.emod_lt_of_pos (u i) (show 0 < (q : ℤ) by omega)
    omega
  refine ⟨fun i => ⟨_, lt i⟩, ?_⟩
  funext i
  simp only [representative, Pi.add_apply, nsmul_eq_mul, Int.toNat_of_nonneg (nn i)]
  exact (Int.emod_add_mul_ediv _ _).symm

variable [Nonempty X]

private theorem initial (hq : 0 < q) : ∃ F, A.Period q F := by
  obtain ⟨x⟩ := ‹Nonempty X›
  refine ⟨fun u => A.act (quotient q u) x, ?_⟩
  intro u v
  have eq : quotient q (u + q • v) = quotient q u + v := by
    funext i
    simp only [quotient, Pi.add_apply, nsmul_eq_mul]
    exact Int.add_mul_ediv_left _ _ (show (q : ℤ) ≠ 0 by omega)
  dsimp only
  rw [eq, add_comm, A.add]

/-- A single length controls the endpoints over every coset of the period lattice. -/
private theorem choose_length (hq : 0 < q) (p : A.Period q F) (v : L n)
    {ε : ℝ} (he : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ ∀ u, A.d (F u) (A.act (m • v) (F u)) ≤
      ((m * q : ℕ) : ℝ) * (A.tau v / q + ε) := by
  obtain ⟨x, close⟩ := A.approx v (half_pos he)
  let dist (a : Fin n → Fin q) := A.d (F (representative a)) x
  obtain ⟨b, _, large⟩ := univ.exists_max_image dist ⟨fun _ => ⟨0, hq⟩, mem_univ _⟩
  obtain ⟨m, big⟩ := exists_nat_gt (4 * dist b / ε)
  have h₀ : 0 ≤ dist b := A.nn _ _
  have hm : 0 < (m : ℝ) :=
    lt_of_le_of_lt (div_nonneg (mul_nonneg (by norm_num) h₀) he.le) big
  refine ⟨m, Nat.cast_pos.mp hm, fun u => ?_⟩
  obtain ⟨a, ha⟩ := decompose hq u
  rw [ha, p, ← A.add (m • v), add_comm (m • v), A.add, A.iso]
  let y := F (representative a)
  have bound : A.d y x ≤ dist b := large a (mem_univ _)
  have via : A.d y (A.act (m • v) y) ≤ 2 * A.d y x + m * A.d x (A.act v x) := by
    have right := A.tri x (A.act (m • v) x) (A.act (m • v) y)
    rw [A.iso, A.symm x y] at right
    linarith only [right, A.tri y x (A.act (m • v) y), A.steps v x m]
  have qpos : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have one : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q from hq)
  have slack : (m : ℝ) * ε ≤ m * q * ε :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hm.le one) he.le
  rw [Nat.cast_mul, mul_add, mul_assoc _ _ (A.tau v / q), mul_div_cancel₀ _ qpos.ne']
  exact via.trans (by
    linarith only [bound, (div_lt_iff₀ he).mp big, slack,
      mul_le_mul_of_nonneg_left close.le hm.le])

/-- Enforce finitely many bounds by successively averaging, preserving all earlier ones. -/
theorem smooth (A : Action n X) {q : ℕ} (hq : 0 < q) (S : Finset (L n)) {ε : ℝ} (he : 0 < ε) :
    ∃ F : L n → X, A.Period q F ∧ ∀ v ∈ S, A.Cost F v (A.tau v / q + ε) := by
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨F, p⟩ := A.initial hq
    exact ⟨F, p, by simp⟩
  | @insert v S _ ih =>
    obtain ⟨F, p, old⟩ := ih
    obtain ⟨m, hm, ends⟩ := A.choose_length hq p v he
    have hM := Nat.mul_pos hm hq
    refine ⟨A.meanAlong F v hM, A.mean_period p v hM, fun w hw => ?_⟩
    rcases mem_insert.mp hw with rfl | hw
    · intro u
      apply (mul_le_mul_iff_right₀ (show 0 < ((m * q : ℕ) : ℝ) from Nat.cast_pos.mpr hM)).mp
      refine (A.mean_endpoints F _ hM u).trans ?_
      rw [mul_nsmul, p]
      exact ends u
    exact A.mean_cost v hM (old w hw)

end
end Quasiflats.Action
