import MeanTree.FitDrop

/-! # Weighted fitting by successive maximal pairs

At each step merge a pair of maximum off-diagonal similarity. To decide
which index survives, compare its total gap against all ordered pairs
of other active indices. This deterministic rule pays for the expansion
using the defect lost at the merge.
-/

namespace MeanTree
open Finset
open scoped Classical

namespace Merge

variable {I : Type} {A : Finset I} {s : Kernel I} {w : I → ℝ} {b c K : ℝ}

private def Bounded (A : Finset I) (s : Kernel I) (c : ℝ) : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, i ≠ j → s i j ≤ c

private def Solved (A : Finset I) (w : I → ℝ) (s : Kernel I) (b c K : ℝ) : Prop :=
  ∃ t : Kernel I, Shape t b c ∧ error (avg A w) s t ≤ K * triples (avg A w) s

/-- Choose a maximal pair and order it by the contributions of its
two rows to triples involving two other active indices. -/
private theorem pick (hs : Similar s b) (w : I → ℝ) (many : 1 < A.card) :
    ∃ x y : I, ∃ U : Finset I, x ∈ A ∧ y ∈ A ∧ x ≠ y ∧ x ∉ U ∧ y ∉ U ∧
      A = insert x (insert y U) ∧ Bounded A s (s x y) ∧
      through (avg U w) s x ≤ through (avg U w) s y := by
  let P := (A ×ˢ A).filter fun p => p.1 ≠ p.2
  obtain ⟨a, ha, b', hb, ne⟩ := one_lt_card.mp many
  have pair : (a,b') ∈ P := mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩, ne⟩
  obtain ⟨⟨x,y⟩, hxy, best⟩ := P.exists_max_image (fun p => s p.1 p.2) ⟨_, pair⟩
  have hx : x ∈ A := (mem_product.mp (mem_filter.mp hxy).1).1
  have hy : y ∈ A := (mem_product.mp (mem_filter.mp hxy).1).2
  have xy : x ≠ y := (mem_filter.mp hxy).2
  have top : Bounded A s (s x y) := by
    intro i hi j hj ij
    exact best (i,j) (mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩, ij⟩)
  let U := (A.erase x).erase y
  have xu : x ∉ U := by simp [U]
  have yu : y ∉ U := by simp [U]
  have eq : A = insert x (insert y U) := by
    have hy' : y ∈ A.erase x := mem_erase.mpr ⟨xy.symm, hy⟩
    unfold U
    rw [insert_erase hy', insert_erase hx]
  rcases le_total (through (avg U w) s x) (through (avg U w) s y) with le | le
  · exact ⟨x,y,U,hx,hy,xy,xu,yu,eq,top,le⟩
  · rw [insert_comm] at eq
    rw [hs.symm x y] at top
    exact ⟨y,x,U,hy,hx,xy.symm,yu,xu,eq,top,le⟩

private theorem small (hA : A.card ≤ 1) (hw : ∀ i, 0 ≤ w i)
    (hd : ∀ i, s i i = b) (hb : 0 ≤ b) (hc : 0 ≤ c) (hK : 0 ≤ K) :
    Solved A w s b c K := by
  let t : Kernel I := raise b (fun _ _ => 0)
  have ht : Shape t b c := flat hb hc
  have eq : error (avg A w) s t = 0 := by
    simp only [error, avg]
    refine sum_eq_zero fun i hi => ?_
    apply mul_eq_zero_of_right
    refine sum_eq_zero fun j hj => ?_
    rw [card_le_one.mp hA i hi j hj, hd, ht.diag, sub_self, abs_zero, mul_zero]
  exact ⟨t, ht, eq.trans_le (mul_nonneg hK (triples_nn fun i _ => hw i))⟩

private theorem solve (hs : Similar s b) (hd : ∀ i, s i i = b) (hb : 0 ≤ b)
    (hK : 0 ≤ K) (A : Finset I) :
    ∀ (w : I → ℝ) (c : ℝ), (∀ i, 0 ≤ w i) → (∀ i, 1 ≤ K * w i) →
      0 ≤ c → Bounded A s c → Solved A w s b c K := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    intro w c hw hm hc bound
    by_cases few : A.card ≤ 1
    · exact small few hw hd hb hc hK
    obtain ⟨x,y,U,hx,hy,ne,xu,yu,eq,top,prefer⟩ := pick hs w (lt_of_not_ge few)
    have sub : insert x U ⊂ A := by
      rw [eq, insert_comm]
      exact ssubset_insert (by simp [ne.symm, yu])
    have smaller : Bounded (insert x U) s (s x y) :=
      fun i hi j hj ij => top i (sub.1 hi) j (sub.1 hj) ij
    have pos (i : I) : 0 ≤ kept w x y i := (hw i).trans (le_kept hw x y i)
    have mass (i : I) : 1 ≤ K * kept w x y i :=
      (hm i).trans (mul_le_mul_of_nonneg_left (le_kept hw x y i) hK)
    obtain ⟨t, ht, he⟩ := ih _ sub _ _ pos mass (hs.nn x y) smaller
    have ex := expanded x y ht (hs.nn x y) (hs.le x y)
    have cap := bound x hx y hy ne
    have high (i) (hi : i ∈ U) : s x i ≤ s x y ∧ s y i ≤ s x y := by
      have ha := sub.1 (mem_insert_of_mem hi)
      exact ⟨top x hx i ha (fun h => xu (h.symm ▸ hi)),
        top y hy i ha (fun h => yu (h.symm ▸ hi))⟩
    refine ⟨expand x y b (s x y) t,
      ⟨ex.sim, ex.diag, ex.ultra, fun i j ij => (ex.off i j ij).trans cap⟩, ?_⟩
    rw [eq]
    exact (error_expand hw hs hd xu yu ne high ht).trans
      ((add_le_add he le_rfl).trans (budget hK hw (hm x) hs hd xu yu ne prefer))

end Merge

variable {I : Type} [Fintype I] {w : I → ℝ} {s : Kernel I} {b : ℝ}

/-- For equal diagonals the loss is at most the ordered triple defect
times any upper bound for the reciprocal weights. -/
theorem fit_bound {K : ℝ} (hw : ∀ i, 0 ≤ w i) (hs : Similar s b) (hd : ∀ i, s i i = b)
    (hK : 0 ≤ K) (hm : ∀ i, 1 ≤ K * w i) :
    ∃ t : Kernel I, Similar t b ∧ Ultra t ∧ (∀ i, t i i = b) ∧
      loss w s t ≤ K * Hyp w s := by
  rcases isEmpty_or_nonempty I with empty | nonempty
  · exact ⟨s, hs, fun i => isEmptyElim i, hd, by simp [loss, Hyp]⟩
  obtain ⟨i⟩ := nonempty
  have hb := (hs.nn i i).trans (hs.le i i)
  obtain ⟨t, ht, le⟩ := Merge.solve hs hd hb hK univ w b hw hm hb
    (fun x _ y _ _ => hs.le x y)
  exact ⟨t, ht.sim, ht.ultra, ht.diag, le⟩

/-- In particular the coefficient is 2k for masses at least 1/(2k). -/
theorem fit {k : ℕ} (hw : Prob w) (hs : Similar s b) (hd : ∀ i, s i i = b)
    (hm : ∀ i, 1 ≤ 2 * (k : ℝ) * w i) :
    ∃ t : Kernel I, Similar t b ∧ Ultra t ∧ (∀ i, t i i = b) ∧
      loss w s t ≤ 2 * k * Hyp w s :=
  fit_bound hw.nn hs hd (mul_nonneg zero_le_two (Nat.cast_nonneg k)) hm

end MeanTree
