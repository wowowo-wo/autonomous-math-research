import TripleReports.ExamplesTable
import TripleReports.Cap

/-! # Sharpness after clipping

At maximum threshold both graphs contain the edges xv, yu and all edges
from v to the copies of z. The first graph also contains xy and the
second contains vy, so both are connected at that threshold.
-/

namespace TripleReports.Examples

open Label

private theorem unchanged_of_tree {n : ℕ} (hn : 5 ≤ n)
    {d : Fin n → Fin n → ℝ} (hd : IsMetric d) (w : Label → Label → ℝ) (t : ℝ)
    (off : ∀ i j, i ≠ j → d i j = w (label i) (label j))
    (bound : ∀ i j, w i j ≤ t) (xv : w x v = t) (yu : w y u = t) (vz : w v z = t)
    (bridge : w x y = t ∨ w v y = t) : clip d = d := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let c : Fin n := ⟨2,by omega⟩
  let s : Fin n := ⟨3,by omega⟩
  have link {i j : Fin n} (ne : label i ≠ label j) (h : w (label i) (label j) = t) :
      (long d t).Reachable i j := by
    have ij : i ≠ j := fun e => ne (congrArg label e)
    have e := (off i j ij).trans h
    exact SimpleGraph.Adj.reachable ⟨ij,e.ge,by rw [hd.symm,e]⟩
  have rs : (long d t).Reachable a s := link (by decide : x ≠ v) xv
  have rb : (long d t).Reachable a b := by
    rcases bridge with h|h
    · exact link (by decide : x ≠ y) h
    exact rs.trans (link (by decide : v ≠ y) h)
  have rc : (long d t).Reachable a c := rb.trans (link (by decide : y ≠ u) yu)
  have reach (j : Fin n) : (long d t).Reachable a j := by
    by_cases h₀ : j.val = 0
    · rw [show j = a from Fin.ext h₀]
    by_cases h₁ : j.val = 1
    · rw [show j = b from Fin.ext h₁]
      exact rb
    by_cases h₂ : j.val = 2
    · rw [show j = c from Fin.ext h₂]
      exact rc
    by_cases h₃ : j.val = 3
    · rw [show j = s from Fin.ext h₃]
      exact rs
    have hz : label j = z := by simp [label,h₀,h₁,h₂,h₃]
    apply rs.trans
    apply link
    · rw [hz]
      exact (by decide : v ≠ z)
    rw [hz]
    exact vz
  have big : Big d t a := by
    let f : Fin n → {j // (long d t).Reachable a j} := fun j => ⟨j,reach j⟩
    have inj : Function.Injective f := fun _ _ h => congrArg Subtype.val h
    have hc := Nat.card_le_card_of_injective f inj
    rw [Nat.card_fin] at hc
    exact hn.trans hc
  have size : 5 ≤ Fintype.card (Fin n) := by simpa using hn
  have lower (i : Fin n) : t ≤ cap d i :=
    (le_cap size hd.nonneg i t).mpr (big.of_reachable (reach i))
  funext i j
  by_cases h : i = j
  · rw [h,clip_self size hd.nonneg hd.refl,hd.refl]
  have ub := (off i j h).le.trans (bound _ _)
  exact min_eq_left (le_min (ub.trans (lower i)) (ub.trans (lower j)))

/-- Every coordinate in each of the two example metrics survives clipping. -/
theorem unchanged (n : ℕ) (hn : 5 ≤ n) (R : ℝ) (h : 1 ≤ R) :
    clip (left (n := n) (clipTable R)) = left (clipTable R) ∧
    clip (right (n := n) (clipTable R)) = right (clipTable R) := by
  have c := clip_certified h
  constructor
  · refine unchanged_of_tree hn (c.left n) (fun i j => (clipTable R i j).1)
      (clipFactor R) ?_ (fun i j => (clip_bounds h i j).1) rfl rfl rfl (.inl rfl)
    intro i j ne
    rw [left,pair,ite_eq_right ne]
  refine unchanged_of_tree hn (c.right n) (fun i j => (clipTable R i j).2)
    (height R) ?_ (fun i j => (clip_bounds h i j).2) rfl rfl rfl (.inr rfl)
  intro i j ne
  rw [right,pair,ite_eq_right ne]

/-- The two-input factor for clipped distances is attained on every
number of labels at least five, with the distinguished pair at 0 and 1. -/
theorem clipped (n : ℕ) (hn : 5 ≤ n) (R : ℝ) (h : 1 ≤ R) :
    ∃ (d e : Fin n → Fin n → ℝ) (x y : Fin n), x ≠ y ∧
      IsMetric d ∧ IsMetric e ∧ Agree R d e ∧ clip d x y = clipFactor R * clip e x y := by
  have c := clip_certified h
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have ne : i ≠ j := fun eq => (by decide : (0:ℕ) ≠ 1) (congrArg Fin.val eq)
  refine ⟨_,_,i,j,ne,c.left n,c.right n,c.agree n,?_⟩
  obtain ⟨d,e⟩ := unchanged n hn R h
  rw [d,e,left,right,pair,ite_eq_right ne]
  change clipFactor R = clipFactor R * 1
  rw [mul_one]

end TripleReports.Examples
