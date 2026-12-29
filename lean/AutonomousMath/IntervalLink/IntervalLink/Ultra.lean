import IntervalLink.UltraExact
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Low bits and forced pairs in an ordered ultrametric

At level k the classes are residues modulo 2^k. If two labels differ
by exactly 2^k then their span contains no third label in their class.
The distances at consecutive levels differ by a factor strictly above q.
-/

namespace IntervalLink
open Finset

/-- The strong triangle inequality, used together with Metric. -/
def Ultra {V : Type*} (d : V → V → ℝ) : Prop :=
  ∀ x y z, d x z ≤ max (d x y) (d y z)

variable {n h k : ℕ} {q : ℝ} {x y : Fin n}

private noncomputable def separation (h : ℕ) (q : ℝ) (x y : Fin n) (k : ℕ) : ℝ :=
  if x.val ≡ y.val [MOD 2^k] then 0 else (q+1)^(h-k)

/-- The maximum separation of the low-bit partitions. A final discrete
level separates labels that agree on all h low bits. -/
noncomputable def bitMetric (h : ℕ) (q : ℝ) (x y : Fin n) : ℝ :=
  max (if x = y then 0 else 1) ((range (h+1)).sup' nonempty_range_add_one (separation h q x y))

private theorem bit_nn (x y : Fin n) : 0 ≤ bitMetric h q x y := by
  unfold bitMetric
  exact le_max_of_le_left (by split <;> simp)

private theorem bit_one (ne : x ≠ y) : 1 ≤ bitMetric h q x y := by
  unfold bitMetric
  exact le_max_of_le_left (by rw [ite_eq_right ne])

private theorem sep_le (hk : k ≤ h) (x y : Fin n) :
    separation h q x y k ≤ bitMetric h q x y :=
  le_max_of_le_right (le_sup' _ (mem_range.mpr (Nat.lt_succ_of_le hk)))

private theorem bit_high (hk : k ≤ h) (ne : ¬ x.val ≡ y.val [MOD 2^k]) :
    (q+1)^(h-k) ≤ bitMetric h q x y := by
  simpa [separation, ne] using (sep_le (q := q) hk x y)

/-- Each level, including the discrete one, satisfies the strong triangle
inequality because agreement is an equivalence relation. -/
theorem bit_ultra (n h : ℕ) (q : ℝ) : Ultra (bitMetric (n := n) h q) := by
  intro x y z
  apply max_le
  · by_cases xy : x = y
    · subst y
      exact le_max_of_le_right (le_max_left _ _)
    by_cases xz : x = z
    · rw [ite_eq_left xz]
      exact le_max_of_le_left (bit_nn _ _)
    rw [ite_eq_right xz]
    exact le_max_of_le_left (bit_one xy)
  apply sup'_le
  intro k hk
  have kh := Nat.le_of_lt_succ (mem_range.mp hk)
  unfold separation
  split
  · exact le_max_of_le_left (bit_nn _ _)
  rename_i xz
  by_cases xy : x.val ≡ y.val [MOD 2^k]
  · exact le_max_of_le_right (bit_high kh (fun yz => xz (xy.trans yz)))
  exact le_max_of_le_left (bit_high kh xy)

theorem bit_metric (n h : ℕ) (q : ℝ) : Metric (bitMetric (n := n) h q) := by
  refine ⟨bit_nn, ?_, fun _ _ ne => zero_lt_one.trans_le (bit_one ne), ?_, ?_⟩
  · intro x
    simp [bitMetric, separation, Nat.ModEq]
  · intro x y
    have eq : separation h q x y = separation h q y x := by
      funext i
      unfold separation
      by_cases he : x.val ≡ y.val [MOD 2^i]
      · rw [ite_eq_left he, ite_eq_left he.symm]
      rw [ite_eq_right he, ite_eq_right (fun e => he e.symm)]
    by_cases he : x = y
    · rw [he]
    rw [bitMetric, bitMetric, eq, ite_eq_right he, ite_eq_right (Ne.symm he)]
  intro x y z
  exact (bit_ultra n h q x y z).trans (max_le_add_of_nonneg (bit_nn _ _) (bit_nn _ _))

private theorem bit_low (hq : 1 ≤ q) (xy : y.val = x.val + 2^k) :
    bitMetric h q x y ≤ (q+1)^(h-(k+1)) := by
  have one : 1 ≤ q + 1 := by linarith
  apply max_le
  · exact le_trans (by split <;> simp) (one_le_pow₀ one)
  apply sup'_le
  intro i _
  unfold separation
  split
  · exact zero_le_one.trans (one_le_pow₀ one)
  rename_i ne
  have ki : k < i := by
    by_contra! hi
    apply ne
    rw [xy]
    exact Nat.left_modEq_add_iff.mpr (pow_dvd_pow 2 hi)
  exact pow_le_pow_right₀ one (by omega)

/-- Every gap 2^k below the h-th binary level is forced. -/
theorem bit_forced (hq : 1 ≤ q) (hk : k < h) (gap : y.val = x.val + 2^k) :
    Forced (bitMetric h q) q x y := by
  have pos : 0 < (2:ℕ)^k := Nat.pow_pos (by decide)
  apply forced_of_interior (bit_metric n h q) (by omega)
  intro z hxz hzy
  have ne : ¬ x.val ≡ z.val [MOD 2^k] := by
    intro eq
    have := Nat.le_of_dvd (show 0 < z.val - x.val by omega) eq.dvd'
    omega
  calc
    _ ≤ q * (q+1)^(h-(k+1)) :=
      mul_le_mul_of_nonneg_left (bit_low hq gap) (zero_le_one.trans hq)
    _ < (q+1) * (q+1)^(h-(k+1)) :=
      mul_lt_mul_of_pos_right (by linarith) (pow_pos (by linarith) _)
    _ = (q+1)^(h-k) := by rw [← pow_succ', show h-(k+1)+1 = h-k by omega]
    _ ≤ bitMetric h q x z := bit_high hk.le ne

/-- The possible left endpoints at a fixed gap form an initial segment. -/
private abbrev Gaps (n h : ℕ) := (i : Fin h) × Fin (n - 2^i.val)

private def ends (w : Gaps n h) : Fin n × Fin n :=
  (⟨w.2.val, w.2.isLt.trans_le (Nat.sub_le _ _)⟩,
    ⟨w.2.val + 2^w.1.val, Nat.lt_sub_iff_add_lt.mp w.2.isLt⟩)

private theorem ends_injective : Function.Injective (@ends n h) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ he
  have hx : a.val = b.val := congrArg (fun p => p.1.val) he
  have hy : a.val + 2^i.val = b.val + 2^j.val := congrArg (fun p => p.2.val) he
  have ij : i = j := Fin.ext ((Nat.pow_right_inj (a := 2) (by decide)).mp (by omega))
  subst j
  rw [show a = b from Fin.ext hx]

private theorem gap_card (hn : 2^h ≤ n) :
    Fintype.card (Gaps n h) + 2^h = n*h + 1 ∧ n*h ≤ 2 * Fintype.card (Gaps n h) := by
  unfold Gaps
  simp only [Fintype.card_sigma, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => n - 2^i)]
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ, Nat.mul_succ]
    rw [Nat.pow_succ] at hn ⊢
    obtain ⟨a,b⟩ := ih (by omega)
    omega

/-- There are exactly n*h - (2^h - 1) proposed pairs. All of them must
occur in any serving edge set, regardless of the orientation of storage. -/
theorem bit_count (hn : 2^h ≤ n) (hq : 1 ≤ q) {E : Finset (Fin n × Fin n)}
    (he : Hits (bitMetric h q) E q) :
    n*h + 1 ≤ E.card + 2^h ∧ n*h ≤ 2 * E.card := by
  have count : Fintype.card (Gaps n h) ≤ (orderedEdges E).card := by
    rw [← card_univ]
    refine card_le_card_of_injOn ends ?_ ends_injective.injOn
    intro w _
    exact (bit_forced (x := (ends w).1) (y := (ends w).2) hq w.1.isLt rfl).mem_hits he
  obtain ⟨exact_count, half⟩ := gap_card hn
  have := count.trans (card_orderedEdges_le E)
  omega

/-- Even for ultrametrics, every fixed finite stretch needs a number of
edges of order n log n. -/
theorem hits_ultra (n h : ℕ) (hn : 2^h ≤ n) (q : ℝ) (hq : 1 ≤ q) :
    ∃ d : Fin n → Fin n → ℝ, Metric d ∧ Ultra d ∧
      ∀ E, Hits d E q → n*h ≤ 2 * E.card :=
  ⟨bitMetric h q, bit_metric n h q, bit_ultra n h q, fun _ he => (bit_count hn hq he).2⟩

end IntervalLink
