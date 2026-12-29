import LevelTrees.UpperParts
import LevelTrees.UpperBands

/-! # Buying the edges below each cap -/

namespace LevelTrees.Upper
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {d : Table V} {r : V → ℝ}
  {A : Finset V} {E F : Edges V} {b D : ℝ} {p : ℕ}

def cross (f : V → V) (b : ℝ) : Table V :=
  fun x y => if f x = f y then 0 else b

private theorem cross_nn (f : V → V) (hb : 0 ≤ b) (x y : V) : 0 ≤ cross f b x y := by
  unfold cross
  split
  · exact le_rfl
  exact hb

/-- A connected set bearing k distinct colors has at least k−1 edges
with different colors at the ends. -/
theorem Span.crossing (h : Span E A) (f : V → V) (hb : 0 ≤ b) :
    ((A.image f).card : ℝ)*b ≤ b + length (cross f b) E := by
  induction E using Finset.strongInductionOn generalizing A with
  | _ E ih =>
    by_cases ne : E.Nonempty
    · obtain ⟨e,he⟩ := ne
      by_cases alt : Joined (E.erase e) e.1 e.2
      · refine (ih _ (erase_ssubset he) (h.erase_of_redundant alt)).trans (by
          apply add_le_add le_rfl
          exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ =>
            cross_nn f hb _ _)
      let L := side A (E.erase e) e.1
      let R := side A (E.erase e) e.2
      have left := ih _ (Finset.ssubset_of_subset_of_ssubset (trim_sub _ L) (erase_ssubset he))
        (h.side_span e.1)
      have right := ih _ (Finset.ssubset_of_subset_of_ssubset (trim_sub _ R) (erase_ssubset he))
        (h.side_span e.2)
      have eq : ((A.image f).card : ℝ) + ((L.image f ∩ R.image f).card : ℝ) =
          (L.image f).card + ((R.image f).card : ℝ) := by
        rw [h.side_union he,image_union]
        exact_mod_cast card_union_add_card_inter (L.image f) (R.image f)
      have extra : b ≤ cross f b e.1 e.2 + ((L.image f ∩ R.image f).card : ℝ)*b := by
        unfold cross
        split
        next a =>
          have ml : e.1 ∈ L := side_mem.mpr ⟨(h.inside _ he).1,Joined.refl _ _⟩
          have mr : e.2 ∈ R := side_mem.mpr ⟨(h.inside _ he).2,Joined.refl _ _⟩
          have ne : (L.image f ∩ R.image f).Nonempty :=
            ⟨f e.1,mem_inter.mpr ⟨mem_image_of_mem f ml,a.symm ▸ mem_image_of_mem f mr⟩⟩
          rw [zero_add]
          exact le_mul_of_one_le_left hb (by exact_mod_cast card_pos.mpr ne)
        exact le_add_of_nonneg_right (by positivity)
      linarith only [extra,left,right,congrArg (· * b) eq,h.side_lengths he alt (cross f b)]
    · rw [not_nonempty_iff_eq_empty.mp ne] at h ⊢
      have one : (A.image f).card ≤ 1 := by
        refine card_image_le.trans (card_le_one.mpr fun x hx y hy => ?_)
        exact (h.join x hx y hy).agree (f := id) (by simp)
      simp only [length,sum_empty,add_zero]
      exact mul_le_of_le_one_left hb (by exact_mod_cast one)

def light (d : Table V) (b : ℝ) (E : Edges V) :=
  E.filter fun e => d e.1 e.2 < b

private theorem charge_edge (hb : 0 ≤ b) {f : V → V} (st : ∀ e ∈ light d b E, f e.1 = f e.2) :
    length d (light d b E) + length (cross f b) E ≤ length (cap d b) E := by
  unfold length light
  rw [sum_filter,← sum_add_distrib]
  refine sum_le_sum fun e he => ?_
  unfold cap cross
  by_cases l : d e.1 e.2 < b
  · have eq := st e (mem_filter.mpr ⟨he,l⟩)
    simp [l,eq,min_eq_left l.le]
  rw [ite_eq_right l,zero_add,min_eq_right (le_of_not_gt l)]
  split
  · exact hb
  exact le_rfl

theorem length_biUnion {I : Type} (hd : Metric d) (S : Finset I) (e : I → Edges V) :
    length d (S.biUnion e) ≤ ∑ i ∈ S, length d (e i) := by
  induction S using Finset.induction_on with
  | empty => simp [length]
  | @insert i S ni ih =>
    rw [biUnion_insert,sum_insert ni]
    exact (length_union hd _ _).trans (add_le_add le_rfl ih)

variable [Fintype V]

private theorem charge_level {i : ℕ} {f : V → V}
    (hD : 0 ≤ D) (a : Roots F r f) (h : Span E (level r (band D p (i+1))))
    (sub : light d (band D p i) E ⊆ F) :
    length d (light d (band D p i) E) + (∑ x ∈ univ.image f, toll D p (r x) i) ≤
      band D p i + length (cap d (band D p i)) E := by
  have hb := band_nn hD p i
  have cost := charge_edge hb (f := f) (d := d) (E := E) fun e he => a.stable e (sub he)
  have count := h.crossing f hb
  have sub' : (univ.image f).filter (fun x => band D p (i+1) ≤ r x) ⊆
      (level r (band D p (i+1))).image f := by
    intro x hx
    obtain ⟨mem,le⟩ := mem_filter.mp hx
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,le⟩,in_group.mp (a.mem mem)⟩
  unfold toll
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  linarith only [cost,count,mul_le_mul_of_nonneg_right
    (Nat.cast_le (α := ℝ) |>.mpr (card_le_card sub')) hb]

private theorem charge_roots {f : V → V} (hp : 2 ≤ p) (hD : 0 ≤ D)
    (hr : ∀ x, 0 ≤ r x) (top : ∀ x, r x ≤ D) (size : (positive r).card ≤ p^p) :
    payment r f ≤ D + ∑ i ∈ range p, ∑ x ∈ univ.image f, toll D p (r x) i := by
  rw [sum_comm]
  refine le_trans (sum_le_sum fun x (_ : x ∈ univ.image f) => label_toll p (hr x) (top x)) ?_
  rw [sum_add_distrib]
  apply add_le_add _ le_rfl
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have sub : (univ.image f).filter (fun x => 0 < r x) ⊆ positive r :=
    fun x hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
  have big : (((univ.image f).filter fun x => 0 < r x).card : ℝ) ≤ (p : ℝ)^p := by
    exact_mod_cast (card_le_card sub).trans size
  refine (mul_le_mul_of_nonneg_right big (band_nn hD p p)).trans ?_
  have pos : 0 < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  rw [band,mul_div_cancel₀ _ (pow_pos pos p).ne']

/-- Keep the edges strictly below their cap. At every level each additional
component is paid for by an edge at the cap. Small positive labels left below
the last level cost at most D in total. -/
theorem potential_le_estimate (hd : Metric d) (hp : 2 ≤ p) (hD : 0 ≤ D)
    (hr : ∀ x, 0 ≤ r x) (top : ∀ x, r x ≤ D) (size : (positive r).card ≤ p^p) :
    potential d r ≤ estimate d r D p := by
  choose E span eq using fun i =>
    (mst_best (cap d (band D p i)) (level r (band D p (i+1)))).1
  let e (i : ℕ) := light d (band D p i) (E i)
  let F := (range p).biUnion e
  obtain ⟨f,a⟩ := roots_exist F r
  have per (i : ℕ) (hi : i ∈ range p) :
      length d (e i) + (∑ x ∈ univ.image f, toll D p (r x) i) ≤
        band D p i + mst (cap d (band D p i)) (level r (band D p (i+1))) := by
    rw [← eq i]
    exact charge_level hD a (span i) fun x hx => mem_biUnion.mpr ⟨i,hi,hx⟩
  have sum := sum_le_sum per
  rw [sum_add_distrib] at sum
  have lt : length d F ≤ ∑ i ∈ range p, length d (e i) := length_biUnion hd _ _
  have pay := charge_roots (f := f) hp hD hr top size
  refine le_trans (b := length d F + payment r f) ((potential_best d r).2 (F,f) a) ?_
  unfold estimate
  linarith only [sum,lt,pay]

end
end LevelTrees.Upper
