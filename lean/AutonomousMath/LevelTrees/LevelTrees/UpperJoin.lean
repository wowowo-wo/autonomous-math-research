import LevelTrees.UpperShortcut
import LevelTrees.UpperParts
import LevelTrees.UpperBands

/-! # Connecting component tours at a single level -/

namespace LevelTrees.Upper
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {d : Table V} {r fval : V → ℝ}
  {f : V → V} {E B : Edges V} {b D : ℝ} {p : ℕ}

omit [DecidableEq V] in
theorem cap_le (d : Table V) (b : ℝ) (E : Edges V) :
    length (cap d b) E ≤ length d E :=
  sum_le_sum fun _ _ => min_le_left _ _

/-- Connect k nonempty groups with k−1 extra edges of capped cost at most b. -/
theorem bundles (hd : Metric d) (hb : 0 ≤ b) {S : Finset V} {L : V → Finset V}
    (ne : S.Nonempty) (each : ∀ i ∈ S, (L i).Nonempty)
    (cost : ∀ i ∈ S, ∃ E, Span E (L i) ∧ length d E ≤ fval i) :
    ∃ E, Span E (S.biUnion L) ∧ b + length (cap d b) E ≤ ∑ i ∈ S, (fval i+b) := by
  induction S using Finset.induction_on with
  | empty => simp at ne
  | @insert i S out ih =>
    rw [biUnion_insert,sum_insert out]
    obtain ⟨E,sp,l⟩ := cost i (mem_insert_self _ _)
    have le := (cap_le d b E).trans l
    by_cases h : S.Nonempty
    · have each' (j) (hj : j ∈ S) := each j (mem_insert_of_mem hj)
      obtain ⟨F,sq,t⟩ := ih h each' (fun j hj => cost j (mem_insert_of_mem hj))
      obtain ⟨x,hx⟩ := each i (mem_insert_self _ _)
      obtain ⟨j,hj⟩ := h
      obtain ⟨y,hy⟩ := each' j hj
      have mem : y ∈ S.biUnion L := mem_biUnion.mpr ⟨j,hj,hy⟩
      have hcap := hd.capped hb
      have bound : cap d b x y ≤ b := min_le_right _ _
      refine ⟨_,sp.connect sq hx mem,?_⟩
      linarith only [le,t,length_union hcap E F,length_insert hcap (E ∪ F) x y,bound]
    rw [not_nonempty_iff_eq_empty.mp h]
    simp only [biUnion_empty,union_empty,sum_empty,add_zero]
    exact ⟨E,sp,by linarith only [le]⟩

variable [Fintype V]

private theorem connect_level (hd : Metric d) (a : Roots E r f)
    (hp : 2 ≤ p) (hD : 0 ≤ D) (peak : ∃ x, r x = D)
    (nn : ∀ x ∈ univ.image f, 0 ≤ fval x)
    (cost : ∀ x ∈ univ.image f, ∀ A ⊆ group f x, ∃ F, Span F A ∧ length d F ≤ fval x)
    (i : ℕ) :
    band D p i + mst (cap d (band D p i)) (level r (band D p (i+1))) ≤
      ∑ x ∈ univ.image f, (fval x+toll D p (r x) i) := by
  let A := level r (band D p (i+1))
  let L (x : V) := A ∩ group f x
  have sub : A.image f ⊆ univ.image f := image_subset_image (subset_univ _)
  have ne : (A.image f).Nonempty := by
    obtain ⟨x,hx⟩ := peak
    exact ⟨f x,mem_image_of_mem f (show x ∈ A from
      mem_filter.mpr ⟨mem_univ _,(band_le hD hp _).trans hx.ge⟩)⟩
  have each (x) (hx : x ∈ A.image f) : (L x).Nonempty := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    exact ⟨v,mem_inter.mpr ⟨hv,in_group.mpr rfl⟩⟩
  have eq : (A.image f).biUnion L = A := by
    ext x
    refine ⟨fun mem => ?_,fun hx => mem_biUnion.mpr
      ⟨f x,mem_image_of_mem f hx,mem_inter.mpr ⟨hx,in_group.mpr rfl⟩⟩⟩
    obtain ⟨_,_,mem⟩ := mem_biUnion.mp mem
    exact (mem_inter.mp mem).1
  obtain ⟨F,span,t⟩ := bundles hd (band_nn hD p i) ne each
    (fun x hx => cost x (sub hx) (L x) inter_subset_right)
  rw [eq] at span
  refine le_trans (add_le_add le_rfl ((mst_best _ A).2 F span)) (t.trans ?_)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub fun x hx _ =>
    add_nonneg (nn x hx) (toll_nn hD p (r x) i))
  apply sum_le_sum
  intro x hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  have ge := (mem_filter.mp hv).2.trans (a.high v)
  simp [toll,ge]

/-- Any uniform bound for shortcutting within each component can be
used independently at each level. -/
theorem estimate_le (hd : Metric d) (a : Roots E r f)
    (hp : 2 ≤ p) (hr : ∀ x, 0 ≤ r x) (peak : ∃ x, r x = D)
    (nn : ∀ x ∈ univ.image f, 0 ≤ fval x)
    (cost : ∀ x ∈ univ.image f, ∀ A ⊆ group f x, ∃ F, Span F A ∧ length d F ≤ fval x) :
    estimate d r D p ≤ D + p * (∑ x ∈ univ.image f, fval x) + (p+2:ℝ)*payment r f := by
  have hD : 0 ≤ D := by obtain ⟨x,rfl⟩ := peak; exact hr x
  have h := sum_le_sum (s := range p) fun i _ => connect_level hd a hp hD peak nn cost i
  rw [sum_comm (s := range p) (t := univ.image f)] at h
  unfold estimate payment
  rw [add_assoc,mul_sum,mul_sum,← sum_add_distrib]
  refine add_le_add le_rfl (h.trans (sum_le_sum fun x _ => ?_))
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  exact add_le_add le_rfl (toll_total hD hp (hr x) p)

theorem peak_le_payment (a : Roots E r f) (hr : ∀ x, 0 ≤ r x) (peak : ∃ x, r x = D) :
    D ≤ payment r f := by
  obtain ⟨x,rfl⟩ := peak
  exact (a.high x).trans (single_le_sum (f := r) (fun i _ => hr i)
    (mem_image_of_mem f (mem_univ x)))

theorem estimate_le_potential (hd : Metric d) (hp : 2 ≤ p) (hr : ∀ x, 0 ≤ r x)
    (peak : ∃ x, r x = D) :
    estimate d r D p ≤ (2*(p:ℝ)+1) * potential d r := by
  obtain ⟨⟨E,f⟩,a,eq⟩ := (potential_best d r).1
  change Roots E r f at a
  change length d E + payment r f = _ at eq
  let u (i : V) := 2 * part d E f i
  have nn (i) (_ : i ∈ univ.image f) : 0 ≤ u i :=
    mul_nonneg (by norm_num) (length_nn hd _)
  have cost (i) (hi : i ∈ univ.image f) (A) (sub : A ⊆ group f i) :
      ∃ F, Span F A ∧ length d F ≤ u i := by
    obtain ⟨_,t,l⟩ := (a.span i).open_tour hd (a.mem hi) (a.mem hi)
    obtain ⟨F,sp,len⟩ := t.restrict hd sub
    rw [hd.diag,add_zero] at l
    exact ⟨F,sp,len.trans l⟩
  have upper := estimate_le hd a hp hr peak nn cost
  unfold u at upper
  rw [← mul_sum,parts_length] at upper
  rw [← eq]
  have h : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hn : 0 ≤ payment r f := sum_nonneg fun i _ => hr i
  linarith only [upper,peak_le_payment a hr peak,length_nn hd E,
    mul_nonneg (sub_nonneg.mpr h) hn]

/-- When the labels come from demands, an open tour saves the length of
a longest demand in every component, at every level. -/
theorem estimate_le_opt (hd : Metric d) (hp : 2 ≤ p) (lab : Labels d B r)
    (peak : ∃ x, r x = D) :
    estimate d r D p ≤ (2*(p:ℝ)+3) * opt d B := by
  obtain ⟨E,hE,eq⟩ := (opt_best d B).1
  obtain ⟨f,a⟩ := roots_exist E r
  let u (i : V) := 2 * part d E f i - r i
  have nn (i) (hi : i ∈ univ.image f) : 0 ≤ u i := by
    unfold u
    linarith only [lab.part_le hd hE a hi,lab.nonneg i]
  have cost (i) (hi : i ∈ univ.image f) (A) (sub : A ⊆ group f i) :
      ∃ F, Span F A ∧ length d F ≤ u i := by
    obtain ⟨j,hj,e⟩ := lab.partner hd hE a hi
    obtain ⟨_,t,l⟩ := (a.span i).open_tour hd (a.mem hi) hj
    obtain ⟨F,sp,len⟩ := t.restrict hd sub
    rw [e] at l
    exact ⟨F,sp,len.trans (le_sub_iff_add_le.mpr l)⟩
  have upper := estimate_le hd a hp lab.nonneg peak nn cost
  unfold u at upper
  rw [sum_sub_distrib,← mul_sum,parts_length,← payment] at upper
  rw [← eq]
  linarith only [upper,peak_le_payment a lab.nonneg peak,lab.pay_le hd hE a]

end
end LevelTrees.Upper
