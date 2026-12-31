import DeckOne.Tail
import DeckOne.Charged
import DeckOne.Penalty
import DeckOne.Tilt

/-! Weighted deviation in a single cell, at all biases up to one half. -/
namespace DeckOne
open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {V I J : Type} [Fintype V] [Fintype I] [Fintype J]

private theorem fee_four {n : ℕ} (large : 12 ≤ n) : 4 ≤ fees n := by
  have h : 4 ≤ 2^n := Nat.pow_le_pow_right (n := 2) (i := 2) (by decide) (by omega)
  exact h.trans (Nat.le_add_left _ _)

theorem bias (G : I → SimpleGraph V) (C : J → RootCard)
    (size : Fintype.card J ≤ Fintype.card V)
    (fit : ∀ i x, ∃ j, Fits (G i) x (C j))
    (inj : Function.Injective G) (large : 12 ≤ Fintype.card V)
    (h : ℕ) (far : ∀ i, FarFromCut (G i) h)
    (c : Cell (Sym2 V)) (good : Region c)
    (F : Finset I) (fixed : ∀ i ∈ F, InCell (G i) c)
    (M x y : ℕ) (hp : 0 < x) (hy : x ≤ y)
    (cap : ∀ i ∈ F, (G i).edgeFinset.card ≤ M) :
    2^(h/400000) * F.card * (x^M*y^(Fintype.card V ^ 2 / 4)) ≤
      fees (Fintype.card V) * ((x+y)^(Fintype.card V ^ 2 / 4) * y^M) := by
  obtain ⟨hu, hq, S, hs⟩ := good
  let q := Fintype.card V ^ 2 / 4
  let t := h/400000
  let P := x^M*y^q
  let Z := (x+y)^q * y^M
  have ht : 100000*(4*t) ≤ h := by unfold t; omega
  have fee := fee_four large
  change 2^t * F.card * P ≤ fees (Fintype.card V) * Z
  by_cases low : 5*x ≤ 4*y
  · apply le_trans _ (Nat.mul_le_mul_right Z fee)
    apply tilted inj hu fixed S t q M x y hp low _ hq _ cap
    · unfold q
      omega
    · intro i _
      exact (show 4*t ≤ h by omega).trans (far i S)
  have close : 4*y ≤ 5*x := by omega
  have close' : y ≤ 2*x := by omega
  by_cases small : c.1.card + 2*t ≤ q
  · apply (Nat.mul_le_mul_right P (Nat.mul_le_mul_left _ (cell_capacity inj fixed cap))).trans
    exact (dim_weight hy close' small).trans (Nat.le_mul_of_pos_left _ (by omega))
  let H := F.filter fun i => Heavy (G i) c.1 (4*t)
  let R := rect c.1 S
  let L := fun A => F.filter fun i => Thin (G i) (R A) (4*t)
  have cover : F ⊆ H ∪ univ.biUnion L := by
    intro i hi
    have hn : Fintype.card V ^ 2 / 4 < c.1.card + 4*t := by unfold q at small; omega
    rcases far_alternative (G i) hu hs hn (ht.trans (far i S)) with a|⟨A,b⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,a⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨A,mem_univ _,mem_filter.mpr ⟨hi,b⟩⟩)
  have heavy : ∀ i ∈ H, ∃ z : V,
      2*t ≤ (c.1.filter fun e => ∀ y ∈ e, (G i).Adj z y).card := by
    intro i hi
    obtain ⟨z,hz⟩ := (mem_filter.mp hi).2
    exact ⟨z, (show 2*t ≤ 4*t by omega).trans hz⟩
  have first := charged G C size fit inj c hu t q M x y hp hy close' hq H
    (fun i hi => fixed i (mem_filter.mp hi).1) heavy (fun i hi => cap i (mem_filter.mp hi).1)
  have second (A : Finset V) : 2^t * (L A).card * P ≤ Z := by
    by_cases w : (L A).Nonempty
    · obtain ⟨i,hi⟩ := w
      have a : Thin (G i) (R A) (4*t) := (mem_filter.mp hi).2
      have sub : R A ⊆ c.1 := fun e he => (mem_sdiff.mp (mem_filter.mp he).1).1
      exact thin_penalty inj (fun j hj => fixed j (mem_filter.mp hj).1)
        sub ((show 16*t = 4*(4*t) by ring).trans_le a.1)
        (fun _ he => (mem_filter.mp he).2.2) hy close hq (fun j hj => cap j (mem_filter.mp hj).1)
    simp [not_nonempty_iff_eq_empty.mp w]
  have all := sum_le_sum (s := (univ : Finset (Finset V))) (fun A _ => second A)
  rw [← sum_mul, ← mul_sum, sum_const_nat (fun _ _ => rfl), card_univ, Fintype.card_finset] at all
  apply (Nat.mul_le_mul_right P (Nat.mul_le_mul_left _
     ((card_le_card cover).trans (card_union_le _ _)))).trans
  rw [mul_add, add_mul, fees, add_mul]
  exact Nat.add_le_add first
    ((Nat.mul_le_mul_right P (Nat.mul_le_mul_left _ card_biUnion_le)).trans all)

end
end DeckOne
