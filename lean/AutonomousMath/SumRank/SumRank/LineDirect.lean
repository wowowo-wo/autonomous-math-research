import SumRank.Basic
import Mathlib.Data.Fintype.BigOperators

/-! # Two lists and the paired permutation test

Here n counts pairs, and B is the allowed error on the whole sum.
In the hyperbolicity convention of Jørgensen and Lang these correspond
to order n − 1 and parameter B/2.
-/

namespace SumRank
noncomputable section
open Finset
open scoped Classical

def Lists {X : Type*} (d : X → X → ℝ) (n : ℕ) (B : ℝ) : Prop :=
  ∀ a b : Fin n → X, ¬ Gap (fun i j => d (a i) (b j)) B

abbrev Paired (n : ℕ) := Fin n ⊕ Fin n

def reversal (n : ℕ) : Equiv.Perm (Paired n) := Equiv.sumComm _ _

def JL {X : Type*} (d : X → X → ℝ) (n : ℕ) (B : ℝ) : Prop :=
  ∀ z : Paired n → X, ∃ p : Equiv.Perm (Paired n), p ≠ reversal n ∧
    (∑ i, d (z i) (z (reversal n i))) ≤ (∑ i, d (z i) (z (p i))) + B

def sumDist {X Y : Type*} (d : X → X → ℝ) (e : Y → Y → ℝ) (x y : X × Y) :=
  d x.1 y.1 + e x.2 y.2

def lineDist (x y : ℝ) := |x - y|

variable {X Y : Type*} {d : X → X → ℝ} {e : Y → Y → ℝ} {n : ℕ} {B : ℝ}

theorem lists_iff (d : X → X → ℝ) (n : ℕ) (B : ℝ) : Lists d n B ↔ ¬ Minor d n B := by
  exact ⟨fun h ⟨a,b,q⟩ => h a b q,fun h a b q => h ⟨a,b,q⟩⟩

theorem Lists.assignment (h : Lists d n B) (a b : Fin n → X) :
    ∃ p : Equiv.Perm (Fin n), p ≠ 1 ∧
      (∑ i, d (a i) (b i)) ≤ (∑ i, d (a i) (b (p i))) + B := by
  by_contra! bad
  apply h a b
  intro p hp
  linarith only [bad p hp]

theorem JL.pullback (h : JL d n B) (f : Y → X) (eq : ∀ i j, d (f i) (f j) = e i j) :
    JL e n B := by
  intro z
  obtain ⟨p,hp,le⟩ := h (fun i => f (z i))
  exact ⟨p,hp,by simpa only [eq] using le⟩

theorem JL.swap (h : JL (sumDist d e) n B) : JL (sumDist e d) n B :=
  h.pullback Prod.swap (fun _ _ => add_comm _ _)

namespace Line

private theorem oneWay (z : Paired n → X) {p : Equiv.Perm (Fin n)}
    (hp : p ≠ 1) (le : (∑ i, d (z (.inl i)) (z (.inr i))) ≤
      (∑ i, d (z (.inl i)) (z (.inr (p i)))) + B) :
    ∃ q : Equiv.Perm (Paired n), q ≠ reversal n ∧
      (∑ i, d (z i) (z (reversal n i))) ≤ (∑ i, d (z i) (z (q i))) + B := by
  let q := (Equiv.sumCongr p (Equiv.refl (Fin n))).trans (reversal n)
  refine ⟨q,?_,?_⟩
  · intro eq
    exact hp (Equiv.ext fun i => Sum.inr.inj (congrArg (fun r => r (.inl i)) eq))
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,add_right_comm]
  exact add_le_add_left le _

private def orient (h : Fin n → Prop) : Paired n → Paired n
  | .inl i => if h i then .inl i else .inr i
  | .inr i => if h i then .inr i else .inl i

private theorem twice (h : Fin n → Prop) : Function.Involutive (orient h) := by
  rintro (i|i) <;> by_cases eq : h i <;> simp [orient,eq]

private def orderPairs (h : Fin n → Prop) : Equiv.Perm (Paired n) :=
  Function.Involutive.toPerm _ (twice h)

private theorem commute (h : Fin n → Prop) (i : Paired n) :
    orderPairs h (reversal n i) = reversal n (orderPairs h i) := by
  change orient h (reversal n i) = reversal n (orient h i)
  obtain i|i := i <;> by_cases eq : h i <;> simp [reversal,orient,eq]

/-- A simultaneous change of orientation is conjugation of a competitor. -/
private theorem undo (z : Paired n → X) (h : Fin n → Prop)
    (p : Equiv.Perm (Paired n)) (hp : p ≠ reversal n)
    (le : (∑ i, d (z (orderPairs h i)) (z (orderPairs h (reversal n i)))) ≤
      (∑ i, d (z (orderPairs h i)) (z (orderPairs h (p i)))) + B) :
    ∃ q : Equiv.Perm (Paired n), q ≠ reversal n ∧
      (∑ i, d (z i) (z (reversal n i))) ≤ (∑ i, d (z i) (z (q i))) + B := by
  let s := orderPairs h
  let q := (s.symm.trans p).trans s
  have eq (i : Paired n) : q (s i) = s (p i) := by simp [q]
  refine ⟨q,?_,?_⟩
  · intro bad
    apply hp
    apply Equiv.ext
    intro i
    apply s.injective
    rw [← eq,bad]
    exact (commute h i).symm
  rw [← Equiv.sum_comp s (fun i => d (z i) (z (reversal n i))),
      ← Equiv.sum_comp s (fun i => d (z i) (z (q i)))]
  have rev (i) : reversal n (s i) = s (reversal n i) := (commute h i).symm
  simp only [eq,rev]
  exact le

private theorem heights (s t : Fin n → ℝ) (le : ∀ i, s i ≤ t i)
    (p : Equiv.Perm (Fin n)) :
    (∑ i, lineDist (s i) (t i)) ≤ ∑ i, lineDist (s i) (t (p i)) := by
  calc
    _ = ∑ i, (t i - s i) := by
      refine sum_congr rfl fun i _ => ?_
      rw [lineDist,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (le i))]
    _ = ∑ i, (t (p i) - s i) := by rw [sum_sub_distrib,sum_sub_distrib,Equiv.sum_comp p t]
    _ ≤ _ := by
      refine sum_le_sum fun i _ => ?_
      rw [lineDist,abs_sub_comm]
      exact le_abs_self _

theorem direct (h : Lists d n B) : JL (sumDist d lineDist) n B := by
  intro z
  let before := fun i => (z (.inl i)).2 ≤ (z (.inr i)).2
  let w := fun i => z (orderPairs before i)
  have sorted (i : Fin n) : (w (.inl i)).2 ≤ (w (.inr i)).2 := by
    change (z (orient before (.inl i))).2 ≤ (z (orient before (.inr i))).2
    by_cases b : before i
    · simpa only [orient,ite_eq_left b] using b
    simp only [orient,ite_eq_right b]
    exact le_of_not_ge b
  obtain ⟨p,hp,cost⟩ := h.assignment (fun i => (w (.inl i)).1) (fun i => (w (.inr i)).1)
  have opp := heights (fun i => (w (.inl i)).2) (fun i => (w (.inr i)).2) sorted p
  have le : (∑ i, sumDist d lineDist (w (.inl i)) (w (.inr i))) ≤
      (∑ i, sumDist d lineDist (w (.inl i)) (w (.inr (p i)))) + B := by
    simp only [sumDist,sum_add_distrib]
    linarith only [cost,opp]
  obtain ⟨q,hq,g⟩ := oneWay w hp le
  exact undo z before q hq g

end Line

theorem Lists.jl (h : Lists d n B) : JL d n B := by
  intro z
  obtain ⟨p,hp,le⟩ := h.assignment (fun i => z (.inl i)) (fun i => z (.inr i))
  exact Line.oneWay z hp le

theorem Lists.line (h : Lists d n B) : JL (sumDist d lineDist) n B :=
  Line.direct h

end
end SumRank
