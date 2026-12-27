import R013P14
import Mathlib.Order.Lattice.Nat
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
open Filter Topology

namespace P14
open Finset

/-- Cardinalities of finite collections of distinct displays witnessed on a board. -/
def scores (n : ℕ) : Set ℕ :=
  {a | ∃ M A : Finset Pt, M.card = n ∧ (∀ p ∈ A, four M p) ∧ A.card = a}

noncomputable def optimal (n : ℕ) : ℕ := sSup (scores n)

lemma scores_nonempty (n : ℕ) : (scores n).Nonempty := by
  let f : ℕ → Pt := fun j => (j,0)
  have hf : Function.Injective f := by
    intro i j h
    simpa [f] using h
  refine ⟨0,(range n).image f,∅,?_,by simp,rfl⟩
  rw [card_image_of_injective _ hf,card_range]

variable (strictAll : ∀ M A : Finset Pt, M.Nonempty → (∀ p ∈ A, four M p) → 2*A.card < 3*M.card)
include strictAll

lemma scores_bdd (n : ℕ) (hn : 0 < n) : BddAbove (scores n) := by
  refine ⟨3*n,?_⟩
  rintro _ ⟨M,A,hm,h,rfl⟩
  have := strictAll M A (card_pos.mp (by omega)) h
  omega

theorem optimal_least (n : ℕ) (hn : 0 < n) (M A : Finset Pt)
    (hm : M.card = n) (h : ∀ p ∈ A, four M p) : A.card ≤ optimal n :=
  le_csSup (scores_bdd strictAll n hn) ⟨M,A,hm,h,rfl⟩

theorem optimal_attained (n : ℕ) (hn : 0 < n) :
    ∃ M A : Finset Pt, M.card = n ∧ (∀ p, p ∈ A ↔ four M p) ∧ A.card = optimal n := by
  obtain ⟨M,A,hm,h,ha⟩ := Nat.sSup_mem (scores_nonempty n) (scores_bdd strictAll n hn)
  change A.card = optimal n at ha
  refine ⟨M,A,hm,?_,ha⟩
  intro p
  refine ⟨h p,?_⟩
  intro hp
  by_contra hx
  have h' : ∀ q ∈ insert p A, four M q := by
    intro q hq
    rcases mem_insert.mp hq with he|he
    · exact he.symm ▸ hp
    · exact h q he
  have he := optimal_least strictAll n hn M (insert p A) hm h'
  rw [card_insert_of_notMem hx] at he
  omega

theorem optimal_lt (n : ℕ) (hn : 0 < n) : 2 * optimal n < 3 * n := by
  obtain ⟨M,A,hm,h,ha⟩ := optimal_attained strictAll n hn
  have := strictAll M A (card_pos.mp (by omega)) (fun p => (h p).mp)
  omega

theorem optimal_limit :
    Tendsto (fun n : ℕ => (optimal n : ℝ) / n) atTop (𝓝 (3/2)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨s,hs⟩ := exists_nat_one_div_lt hε
  let t := s + 1
  have ht : 0 < t := Nat.succ_pos s
  have hT : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have hδ : 1 < ε * t := by
    apply (div_lt_iff₀ hT).mp
    simpa [t] using hs
  refine ⟨10*(24*t+2)^2,?_⟩
  intro n hn
  have hn' : 0 < n := lt_of_lt_of_le (Nat.mul_pos (by decide) (Nat.pow_pos (by omega))) hn
  have hN : 0 < (n:ℝ) := Nat.cast_pos.mpr hn'
  have hup : (optimal n : ℝ) / n < 3 / 2 := by
    rw [div_lt_div_iff₀ hN (by norm_num),mul_comm]
    exact_mod_cast optimal_lt strictAll n hn'
  obtain ⟨M,A,hm,h,ha⟩ := eventual t ht n hn
  have hlo : (3*t-1)*n < 2*t*optimal n :=
    ha.trans_le (Nat.mul_le_mul_left _ (optimal_least strictAll n hn' M A hm h))
  have hlo' : (3*(t:ℝ)-1)*n < 2*t*(optimal n:ℝ) := by
    have hc : ((3*t-1:ℕ):ℝ)*n < 2*t*(optimal n:ℝ) := by exact_mod_cast hlo
    rw [Nat.cast_sub (by omega)] at hc
    simpa only [Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] using hc
  rw [Real.dist_eq,abs_of_neg (sub_neg.mpr hup)]
  have hh : 3/2 - ε < (optimal n : ℝ)/n := by
    apply (lt_div_iff₀ hN).mpr
    apply lt_of_mul_lt_mul_left _ hT.le
    nlinarith [mul_lt_mul_of_pos_right hδ hN]
  linarith

def ratios : Set ℝ := {a | ∃ n : ℕ, 0 < n ∧ (optimal n : ℝ) / n = a}

theorem ratio_strict (x : ℝ) (hx : x ∈ ratios) : x < 3/2 := by
  obtain ⟨n,hn,rfl⟩ := hx
  rw [div_lt_div_iff₀ (Nat.cast_pos.mpr hn) (by norm_num),mul_comm]
  exact_mod_cast optimal_lt strictAll n hn

theorem ratio_sup : IsLUB ratios (3/2) := by
  refine ⟨fun _ hx => (ratio_strict strictAll _ hx).le, ?_⟩
  intro y hy
  apply le_of_tendsto (optimal_limit strictAll)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact hy (show (optimal n : ℝ) / n ∈ ratios from ⟨n,hn,rfl⟩)

theorem ratio_no_max : ¬ ∃ a, IsGreatest ratios a := by
  rintro ⟨a,ha⟩
  exact (ratio_strict strictAll a ha.1).not_ge ((ratio_sup strictAll).2 ha.2)

#print axioms ratio_no_max
#print axioms optimal_attained
#print axioms optimal_limit
end P14
