import Recover.Trial
import Recover.Geo
import Recover.Pair
import Recover.Vertex
import Recover.Model
import Recover.WeightModels
import Mathlib.Analysis.Real.Sqrt

/-! # Trials for unknown graph realizations

One mass accounts for every description size. If a trial stops at its
mass threshold without identifying the input, each remaining table has
description cost larger than the trial parameter.
-/

namespace Recover

open Real

theorem trial_scale {n : ℕ} (hn : 2 ≤ n) :
    ∃ A : ℕ, 2 ≤ A ∧ A ≤ n ∧ n ≤ A^4 ∧ (16*A*A : ℕ) ≤ 256 * √(n:ℝ) := by
  let m := n.sqrt.sqrt
  have hp : 0 < m := Nat.sqrt_pos.mpr (Nat.sqrt_pos.mpr (by omega))
  have small : n.sqrt < n := Nat.sqrt_lt.mpr (by nlinarith)
  have hm : m ≤ n.sqrt := Nat.sqrt_le_self _
  refine ⟨m+1, by omega, by omega, ?_, ?_⟩
  · have hs : n.sqrt + 1 ≤ (m+1)^2 := by
      rw [pow_two]
      exact Nat.lt_succ_sqrt n.sqrt
    apply (Nat.lt_succ_sqrt n).le.trans
    rw [← pow_two, show 4 = 2*2 by rfl, pow_mul]
    exact Nat.pow_le_pow_left hs 2
  · have sq : m*m ≤ n.sqrt := Nat.sqrt_le _
    have ub : 16*(m+1)*(m+1) ≤ 256*n.sqrt := by nlinarith
    have rt : (n.sqrt:ℝ) ≤ √(n:ℝ) :=
      Real.le_sqrt_of_sq_le (by rw [pow_two]; exact_mod_cast Nat.sqrt_le n)
    apply le_trans _ (mul_le_mul_of_nonneg_left rt (by norm_num : (0:ℝ) ≤ 256))
    exact_mod_cast ub

private theorem trial_estimate {n J D f w : ℝ}
    (nj : 2 ≤ n) (js : n ≤ J) (dp : 0 < D) (ds : D ≤ n) (fp : 0 ≤ f)
    (hw : w ≤ D * (1 + (J+1))) :
    100*w + (n*D + 4*f + (32*n + 216*f)*(n/D)) ≤
      512*(J*D + n*(n+f)/D) := by
  have nn : 0 ≤ n := by linarith
  have frac : 1 ≤ n/D := (one_le_div dp).mpr ds
  have fs := le_mul_of_one_le_right fp frac
  have ns := mul_nonneg nn (div_nonneg nn dp.le)
  rw [show n*(n+f)/D = (n+f)*(n/D) by rw [← mul_div_assoc, mul_comm n]]
  linarith only [hw, fs, ns, fp, mul_le_mul_of_nonneg_right js dp.le,
    mul_le_mul_of_nonneg_right nj dp.le, dp]

private theorem trial_floor {n A k J : ℕ} (hn : 2 ≤ n) (ha : 2 ≤ A)
    (hs : n ≤ A^4) (h : n + 72*k ≤ J) :
    1/(A:ℝ)^(J+1) < 1/(n:ℝ)^(18*k) := by
  have ap : 1 < (A:ℝ) := by exact_mod_cast (show 1 < A by omega)
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  apply one_div_lt_one_div_of_lt (by positivity)
  apply lt_of_le_of_lt
    (pow_le_pow_left₀ np.le (show (n:ℝ) ≤ (A:ℝ)^4 by exact_mod_cast hs) (18*k))
  rw [← pow_mul]
  exact pow_lt_pow_right₀ ap (by omega)

variable {X : Type} [Fintype X] {U : Domain X}

/-- Complete the verification step either by identifying the remaining
table or by one of the two interruptions in the geometric sweep. -/
theorem Phase.finish {P : Goal X} {D : ℕ} {k : Account U P D} {S : Domain X}
    {A : Table X} (s : Phase k S A) (stop : S.Subsingleton → P S) :
    Plan P S (k.bill S) := by
  rcases sweep (k.met.mono s.sub) s.ready k.hd with done | ⟨N, b, interrupt⟩
  · exact .done (stop done) (k.nn s.sub)
  rcases interrupt with ⟨x, y, a, c⟩ | ⟨y, h, c, z⟩
  · exact s.pair_case b a c
  · exact s.vertex_case h b c z

/-- A common lower cutoff on the scan parameter suffices for all choices
of trial length. The certificates and description sizes enter the guarantee
for each input and do not have to be given to the trial. -/
theorem hidden_trials (hn : 2 ≤ Fintype.card X) (hm : AllMetric U)
    (F : Certificates X) (hf : ∀ d ∈ U, Symmetric (F d) ∧ Cert d (F d))
    (k : Table X → ℕ)
    (hk : ∀ d ∈ U, 0 < k d ∧ k d ≤ Fintype.card X ^ 2 ∧ Realized d (k d)) :
    ∃ L : ℕ, 0 < L ∧ (L:ℝ) ≤ 256 * √(Fintype.card X:ℝ) ∧
      ∀ J D : ℕ, Fintype.card X ≤ J → L ≤ D → D ≤ Fintype.card X →
        ∃ P : Goal X, Plan P U (fun d => 512 * ((J:ℝ)*D +
          (Fintype.card X:ℝ)*(Fintype.card X + (F d).card)/D)) ∧
          ∀ S, S ⊆ U → P S → ¬S.Subsingleton → ∀ d ∈ S, J < Fintype.card X + 72*k d := by
  obtain ⟨A, ha, han, hs, hL⟩ := trial_scale hn
  have ap : 1 < (A:ℝ) := by exact_mod_cast (show 1 < A by omega)
  have lp : 0 < 16*A*A := by positivity
  have desc (d) (hd : d ∈ U) := model_cover (hk d hd).2.2
  obtain ⟨W, floor⟩ := model_mass (U := U) hn ha han (ModelIndex X) (fun _ => model)
    (fun _ size => card_models hn size)
    (fun d hd => ⟨k d, (hk d hd).1, (hk d hd).2.1, desc d hd⟩)
  refine ⟨16*A*A, lp, hL, ?_⟩
  intro J D nj lo ds
  have dp := lp.trans_le lo
  let base := 1 / (A:ℝ)^(J+1)
  have bp : 0 < base := by unfold base; positivity
  have bs : base ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ ap.le)
  obtain ⟨p, funds⟩ := W.clipped ha lo bp bs
  refine ⟨fun S => S.Subsingleton ∨ W.w S ≤ base, ?_, ?_⟩
  · refine (trial p hm dp F hf (fun _ _ _ _ s => s.finish Or.inl)).mono ?_
    intro d hd
    have hw := funds d hd
    rw [show 1/base = (A:ℝ)^(J+1) from one_div_one_div _, log_pow,
      mul_div_cancel_right₀ _ (log_pos ap).ne', Nat.cast_add, Nat.cast_one] at hw
    exact trial_estimate (by exact_mod_cast hn) (by exact_mod_cast nj)
      (by exact_mod_cast dp) (by exact_mod_cast ds) (by positivity) hw
  · intro S sub stop many d hd
    by_contra! cheap
    obtain ⟨i, v, eq⟩ := desc d (sub hd)
    have lower := floor (k d) (hk d (sub hd)).1 (hk d (sub hd)).2.1 i v
    rw [eq] at lower
    have inside := W.mono sub (Set.singleton_subset_iff.mpr hd)
    exact (trial_floor hn ha hs cheap).not_ge
      (lower.trans (inside.trans (stop.resolve_left many)))

end Recover
