import SumRank.LevelsMinor

/-! # A finite metric from two copies of a tournament

Distances within either side are one. In the two cross blocks the
distance tables are translates of the tournament matrix and its transpose.
A strict assignment uses at most two same-side pairs in total.
-/

namespace SumRank.Levels
noncomputable section
open Finset
open scoped Classical

structure Metric {X : Type*} (d : X → X → ℝ) : Prop where
  diag : ∀ x, d x x = 0
  symm : ∀ x y, d x y = d y x
  pos : ∀ {x y}, x ≠ y → 0 < d x y
  tri : ∀ x y z, d x z ≤ d x y + d y z

theorem Metric.nn {X : Type*} {d : X → X → ℝ} (h : Metric d) (x y : X) : 0 ≤ d x y := by
  rcases eq_or_ne x y with rfl|ne
  · exact (h.diag _).ge
  exact (h.pos ne).le

variable {n r m : ℕ} {A : Fin n → Fin n → ℝ}

structure Orientation (A : Fin n → Fin n → ℝ) : Prop where
  diag : ∀ i, A i i = 0
  vals : ∀ i j, A i j = 0 ∨ A i j = -1
  pair : ∀ i j, i ≠ j → A i j + A j i = -1

abbrev Vertex (n : ℕ) := Bool × Fin n

def base (A : Fin n → Fin n → ℝ) (x y : Vertex n) :=
  if x.1 = y.1 then if x.2 = y.2 then (0 : ℝ) else 1
  else if x.1 then 2 + A y.2 x.2 else 2 + A x.2 y.2

theorem diag (A : Fin n → Fin n → ℝ) (x : Vertex n) : base A x x = 0 := by
  simp [base]

theorem symm (A : Fin n → Fin n → ℝ) (x y : Vertex n) : base A x y = base A y x := by
  rcases x with ⟨_|_,i⟩ <;> rcases y with ⟨_|_,j⟩ <;> simp [base,eq_comm]

theorem within {x y : Vertex n} (h : x.1 = y.1) : base A x y ≤ 1 := by
  unfold base
  rw [ite_eq_left h]
  split <;> norm_num

theorem upper (o : Orientation A) (x y : Vertex n) : base A x y ≤ 2 := by
  by_cases s : x.1 = y.1
  · exact (within s).trans (by norm_num)
  rw [base,ite_eq_right s]
  split
  · rcases o.vals y.2 x.2 with e|e <;> linarith
  rcases o.vals x.2 y.2 with e|e <;> linarith

theorem lower (o : Orientation A) {x y : Vertex n} (ne : x ≠ y) : 1 ≤ base A x y := by
  by_cases s : x.1 = y.1
  · have diff : x.2 ≠ y.2 := fun eq => ne (Prod.ext s eq)
    rw [base,ite_eq_left s,ite_eq_right diff]
  rw [base,ite_eq_right s]
  split
  · rcases o.vals y.2 x.2 with e|e <;> linarith
  rcases o.vals x.2 y.2 with e|e <;> linarith

theorem base_metric (o : Orientation A) : Metric (base A) where
  diag := diag A
  symm := symm A
  pos ne := zero_lt_one.trans_le (lower o ne)
  tri x y z := by
    by_cases xy : x = y
    · subst y
      rw [diag,zero_add]
    by_cases yz : y = z
    · subst z
      rw [diag,add_zero]
    linarith only [upper o x z,lower o xy,lower o yz]

private theorem short_pairs (o : Orientation A) (x y : Fin m → Vertex n)
    (gap : Gap (fun i j => base A (x i) (y j)) 0) (S : Finset (Fin m))
    (short : ∀ i ∈ S, (x i).1 = (y i).1) : S.card ≤ 2 := by
  rcases S.eq_empty_or_nonempty with rfl|ne
  · simp
  obtain ⟨i,hi,best⟩ := gap.sink S ne
  have fixed (j) (hj : j ∈ S.erase i) : x i = y j := by
    obtain ⟨diff,mem⟩ := mem_erase.mp hj
    by_contra bad
    exact (best j mem diff).not_ge ((within (short i hi)).trans (lower o bad))
  have size : (S.erase i).card ≤ 1 := by
    apply card_le_one.mpr
    intro j hj k hk
    have eq : y j = y k := (fixed _ hj).symm.trans (fixed _ hk)
    exact gap.distinct_columns fun u => congrArg (base A (x u)) eq
  rw [card_erase_of_mem hi] at size
  omega

private theorem cross_pairs (rank : ¬ Minor A (r+1) 0) (x y : Fin m → Vertex n)
    (gap : Gap (fun i j => base A (x i) (y j)) 0) (S : Finset (Fin m))
    (cross : ∀ i ∈ S, (x i).1 = false ∧ (y i).1 = true) : S.card ≤ r := by
  refine gap.block rank S (fun i => (x i).2) (fun i => (y i).2) (u := 2) zero_lt_one ?_
  intro i hi j hj
  simp [base,(cross _ hi).1,(cross _ hj).2]

theorem base_bound (o : Orientation A) (rank : ¬ Minor A (r+1) 0)
    (x y : Fin m → Vertex n) (gap : Gap (fun i j => base A (x i) (y j)) 0) :
    m ≤ 2*r+2 := by
  let same i := (x i).1 = (y i).1
  let side i := (x i).1 = false
  let T := univ.filter fun i => ¬same i
  have s := short_pairs o x y gap (univ.filter same) (fun _ h => (mem_filter.mp h).2)
  have a : (T.filter side).card ≤ r := by
    refine cross_pairs rank x y gap _ ?_
    intro i hi
    obtain ⟨ht,hl⟩ := mem_filter.mp hi
    have ne : (x i).1 ≠ (y i).1 := (mem_filter.mp ht).2
    change (x i).1 = false at hl
    exact ⟨hl,Bool.eq_true_of_not_eq_false (fun h => ne (hl.trans h.symm))⟩
  have back : Gap (fun i j => base A (y i) (x j)) 0 := by
    have eq : (fun i j => base A (y i) (x j)) = (fun i j => base A (x j) (y i)) :=
      funext fun _ => funext fun _ => symm _ _ _
    rw [eq]
    exact gap.flip
  have b : (T.filter fun i => ¬side i).card ≤ r := by
    refine cross_pairs rank y x back _ ?_
    intro i hi
    obtain ⟨ht,hl⟩ := mem_filter.mp hi
    have ne : (x i).1 ≠ (y i).1 := (mem_filter.mp ht).2
    have eq := Bool.eq_true_of_not_eq_false hl
    exact ⟨Bool.eq_false_of_not_eq_true (fun h => ne (eq.trans h.symm)),eq⟩
  have sizes : (univ.filter same).card + T.card = m := by
    simpa only [card_univ,Fintype.card_fin] using card_filter_add_card_filter_not (s := univ) same
  have splitT := card_filter_add_card_filter_not (s := T) side
  omega

theorem base_rank (o : Orientation A) (rank : ¬ Minor A (r+1) 0) :
    ¬ Minor (base A) (2*r+2+1) 0 := by
  rintro ⟨x,y,gap⟩
  exact (Nat.not_succ_le_self _) (base_bound o rank x y gap)

end
end SumRank.Levels
