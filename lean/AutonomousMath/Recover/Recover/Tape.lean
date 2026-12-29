import Recover.Protocol
import Recover.LowerProbePlan
import Recover.LowerProbeScale

/-! # A common tape preserves both the cost and the output distribution -/
namespace Recover
open Finset
open scoped Classical
noncomputable section

variable {X : Type} {I : Type}

namespace ProbeMixture

def payoff (m : ProbeMixture X) (d : Table X) (u : Table X → ℝ) :=
  ∑ t, m.w t * u ((m.tree t).output d)

theorem payoff_mix [Fintype I] (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) (m : I → ProbeMixture X) (d : Table X) (u : Table X → ℝ) :
    (mix w hw hs m).payoff d u = ∑ i, w i * (m i).payoff d u := by
  unfold payoff
  simp only [mix, mul_sum, mul_assoc]
  exact Fintype.sum_sigma fun t : (i : I) × (m i).Ω =>
    w t.1 * ((m t.1).w t.2 * u (((m t.1).tree t.2).output d))

theorem payoff_branch (x y : X) (R : Finset ℝ) (m : R → ProbeMixture X)
    (d : Table X) (hd : d x y ∈ R) (u : Table X → ℝ) :
    (branch x y R m).payoff d u = (m ⟨d x y,hd⟩).payoff d u := by
  simp only [payoff, branch, ProbeTree.output, hd, dite_true]
  exact marginal m ⟨d x y,hd⟩ fun a => u (((m ⟨d x y,hd⟩).tree a).output d)

end ProbeMixture
namespace Protocol
open ProbeMixture

def payoff : Protocol X → Table X → (Table X → ℝ) → ℝ
  | .output a, _, u => u a
  | .query x y next, d, u => payoff (next (d x y)) d u
  | .coin r _ _ l m, d, u => r * payoff l d u + (1-r) * payoff m d u
  | .draw s _ next, d, u => (∑ i ∈ s, payoff (next i) d u) / s.card

def success (p : Protocol X) (d : Table X) (ε : ℝ) :=
  p.payoff d fun a => if Accurate ε a d then 1 else 0

theorem tapes (p : Protocol X) (F : Finset (Table X)) :
    ∃ m : ProbeMixture X, ∀ d ∈ F, m.mean d = p.expected d ∧
      ∀ u, m.payoff d u = p.payoff d u := by
  induction p with
  | output a =>
    refine ⟨fixed a,?_⟩
    intro d _
    constructor
    · simp [mean,fixed,ProbeTree.queries,expected]
    intro u
    change (∑ _ : Unit, (1:ℝ) * u a) = u a
    simp
  | query x y next ih =>
    choose f h using ih
    let R := F.image (fun d => d x y)
    refine ⟨branch x y R (fun r => f r.val),?_⟩
    intro d hd
    have g : d x y ∈ R := mem_image_of_mem (fun d : Table X => d x y) hd
    constructor
    · rw [mean_branch _ _ _ _ _ g, expected, (h _ d hd).1]
    intro u
    rw [payoff_branch _ _ _ _ _ g,payoff]
    exact (h (d x y) d hd).2 u
  | coin r lo hi l q il iq =>
    obtain ⟨a,ha⟩ := il
    obtain ⟨b,hb⟩ := iq
    let w (i : Bool) := if i then r else 1-r
    have hw (i) : 0 ≤ w i := by cases i <;> simp [w, lo, hi]
    have hs : ∑ i, w i = 1 := by rw [Fintype.sum_bool]; simp [w]
    refine ⟨mix w hw hs (fun i => if i then a else b), ?_⟩
    intro d hd
    simp only [mean_mix, payoff_mix, Fintype.sum_bool, w, ↓reduceIte, Bool.false_eq_true,
      (ha d hd).1, (hb d hd).1, (ha d hd).2, (hb d hd).2, expected, payoff, and_self, implies_true]
  | @draw I s ne next ih =>
    choose f h using ih
    let w := fun _ : s => (s.card : ℝ)⁻¹
    have hp : (0 : ℝ) < s.card := Nat.cast_pos.mpr (card_pos.mpr ne)
    have hw (i) : 0 ≤ w i := inv_nonneg.mpr hp.le
    have hs : ∑ i, w i = 1 := by
      simp only [w, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
      exact mul_inv_cancel₀ hp.ne'
    refine ⟨mix w hw hs (fun i => f i.val), ?_⟩
    intro d hd
    constructor
    · rw [mean_mix,expected,sum_subtype s (fun _ => Iff.rfl) (fun i => (next i).expected d)]
      simp only [w,(h _ d hd).1,← mul_sum,div_eq_inv_mul]
      exact (inferInstance : Fintype ↥s)
    intro u
    rw [payoff_mix,payoff,sum_subtype s (fun _ => Iff.rfl) (fun i => (next i).payoff d u)]
    simp only [w,(h _ d hd).2,← mul_sum,div_eq_inv_mul]
    exact (inferInstance : Fintype ↥s)

theorem lower {C J : Type} [Fintype C] [Fintype J] [Nonempty J]
    (D : (C → J) → Table X) (gap : UnitGap D) (test : OneTest D)
    (p : Protocol X) (good : ∀ z, 2/3 ≤ p.success (fun x y => D z x y / 6) (1/12)) :
    ∃ z, (Fintype.card C : ℝ) * (Fintype.card J - 1 : ℝ) / 6 ≤
      p.expected (fun x y => D z x y / 6) := by
  let Y (z : C → J) : Table X := fun x y => D z x y / 6
  obtain ⟨m,h⟩ := p.tapes (univ.image Y)
  have e (z) := h (Y z) (mem_image_of_mem Y (mem_univ z))
  have ha : Reliable m.w (1/12) (fun t z => (m.tree t).output (Y z)) Y := by
    intro z
    change 2/3 ≤ m.payoff (Y z) (fun t => if Accurate (1/12) t (Y z) then 1 else 0)
    rw [(e z).2]
    exact good z
  obtain ⟨z,hz⟩ := ProbeTree.lower_scaled D gap test 6 (by norm_num) le_rfl
    m.w m.nonneg m.total m.tree ha
  exact ⟨z,hz.trans (e z).1.le⟩

end Protocol

end
end Recover
