import Rips.Cohom
import Mathlib.LinearAlgebra.Dimension.Finite

namespace Rips.Lower.Pairing
open Classical
noncomputable section
variable {X K I : Type} [MetricSpace X] [LinearOrder X] [Field K] {q : ℕ} {r : ℝ}
  (P : Pairing X K I q r) {S T : List X → Prop}
  (lo : ∀ l, small 1 l → l.Pairwise (· < ·) → S l) (hi : ∀ l, T l → small r l)

def witness (i : I) : Cohom K q T :=
  (boundaries K q T).mkQ ⟨P.co i,fun l hl ht => P.closed i l hl (hi l ht)⟩

def evaluate (i : I) : Cohom K q S →ₗ[K] K :=
  (boundaries K q S).liftQ ((P.test i).comp (cycles K q S).subtype) (by
    rintro f ⟨a,ha⟩
    change P.test i f.val = 0
    have h : P.test i (f.val - delta a) = 0 := P.support i _ (by
      intro l hl hs ho
      exact sub_eq_zero.mpr (ha l hl (lo l hs ho)))
    rw [map_sub,P.kills,sub_zero] at h
    exact h)

variable (sub : ∀ l, S l → T l)

theorem evaluate_witness (i j : I) :
    P.evaluate lo i (restrictH K q sub (P.witness hi j)) = if i = j then 1 else 0 :=
  P.dual i j

variable [Fintype I] {V : Type} [AddCommGroup V] [Module K V]

include lo in
theorem factor_independent (a : Cohom K q T →ₗ[K] V) (b : V →ₗ[K] Cohom K q S)
    (h : b.comp a = restrictH K q sub) :
    LinearIndependent K (fun i => a (P.witness hi i)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have e := congrArg ((P.evaluate lo i).comp b) hc
  have eq (j : I) : ((P.evaluate lo i).comp b) (a (P.witness hi j)) =
      if i = j then 1 else 0 := by
    change P.evaluate lo i ((b.comp a) _) = _
    rw [h,P.evaluate_witness]
  simp only [map_sum,map_smul,eq,map_zero,smul_eq_mul] at e
  simpa [mul_ite] using e

include P lo hi in
theorem factor_bound [Module.Finite K V] (a : Cohom K q T →ₗ[K] V)
    (b : V →ₗ[K] Cohom K q S) (h : b.comp a = restrictH K q sub) :
    Fintype.card I ≤ Module.finrank K V :=
  (P.factor_independent lo hi sub a b h).fintype_card_le_finrank

include lo in
theorem range_independent :
    LinearIndependent K (fun i => (restrictH K q sub).rangeRestrict (P.witness hi i)) :=
  P.factor_independent lo hi sub _ (LinearMap.range (restrictH K q sub)).subtype rfl

include P lo hi in
theorem rank_bound :
    (Fintype.card I : Cardinal) ≤ Module.rank K (LinearMap.range (restrictH K q sub)) := by
  simpa using (P.range_independent lo hi sub).cardinal_le_rank

end
end Rips.Lower.Pairing
