import IntervalLink.RowsUpper

/-! # A forced pair needs a full block of relations on its own interval -/
namespace IntervalLink.Linear
open Module Finset
open scoped Classical
noncomputable section

variable {V : Type} [LinearOrder V] [Fintype V] {D : V → V → ℝ} {q : ℝ}
  (K : Type) [Field K] (b : ℕ) {x y : V} {c : V → Prop}

def readCut (c : V → Prop) : VectorAt V K b →ₗ[K] (Fin b → K) :=
  (Pi.basisFun K _).constr K
    (fun p => if c p.1 then (Pi.basisFun K (Fin b)) p.2 else 0)

omit [LinearOrder V] in
theorem read_row (c : V → Prop) (u v : V) (i : Fin b) :
    readCut K b c (row K b u v i) =
      (if c u then Pi.basisFun K (Fin b) i else 0) -
      (if c v then Pi.basisFun K (Fin b) i else 0) := by
  simp only [readCut,row,map_sub,Basis.constr_basis]

theorem vanish (h : Wall D q x y c) {J : Segment V} (hJ : points J ⊆ Set.Icc x y)
    (proper : (J.lo,J.hi) ≠ (x,y)) {t : ℝ} (ht : t ≤ q * D x y) :
    (system D K b).rel J t ≤ LinearMap.ker (readCut K b c) := by
  have ne (a : x ∈ points J) (b : y ∈ points J) : False :=
    proper (Prod.ext
      (le_antisymm a.1 (hJ (show J.lo ∈ points J from ⟨le_rfl,J.ordered⟩)).1)
      (le_antisymm (hJ (show J.hi ∈ points J from ⟨J.ordered,le_rfl⟩)).2 b.2))
  apply generated_le
  rintro ⟨⟨u,v⟩,i⟩ ⟨s,t⟩
  obtain ⟨hu,hv⟩ := seg_le.mp (show points (seg u v) ⊆ points J from s)
  rcases h.2 u v (hJ hu) (hJ hv) (le_trans t ht) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|e
  · exact (ne hu hv).elim
  · exact (ne hv hu).elim
  · change readCut K b c (row K b u v i) = 0
    rw [read_row,propext e,sub_self]

theorem rank_bound {Y : Type} (F : Finset Y) (w : Y → Fin b → K)
    (h : ∀ i, Pi.basisFun K (Fin b) i ∈ Submodule.span K (↑(F.image w) : Set (Fin b → K))) :
    b ≤ F.card := by
  have e : Submodule.span K (↑(F.image w) : Set (Fin b → K)) = ⊤ := by
    apply top_unique
    rw [← (Pi.basisFun K (Fin b)).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact h i
  have p : finrank K (Submodule.span K (↑(F.image w) : Set (Fin b → K))) ≤ F.card :=
    (finrank_span_finset_le_card _).trans card_image_le
  rw [e] at p
  simpa using p

variable {Y : Type} [Fintype Y] (j : Y → Segment V) (s : Y → ℝ) (w : Y → VectorAt V K b)

theorem forced_block (hd : Metric D) (hq : 1 ≤ q) (hs : ∀ z, 0 ≤ s z)
    (h : ∀ I t, 0 ≤ t →
      generated points K j s w I t ≤ (system D K b).rel I t ∧
      (system D K b).rel I t ≤ generated points K j s w I (q*t))
    (f : Forced D q x y) :
    b ≤ (univ.filter (fun z => ((j z).lo,(j z).hi) = (x,y))).card := by
  obtain ⟨c,hc⟩ := f.wall hd hq
  let F := univ.filter (fun z => ((j z).lo,(j z).hi) = (x,y))
  let S := Submodule.span K (↑(F.image (readCut K b c ∘ w)) : Set (Fin b → K))
  have u : generated points K j s w (seg x y) (q * D x y) ≤ S.comap (readCut K b c) := by
    apply generated_le
    intro z g
    change readCut K b c (w z) ∈ S
    by_cases e : ((j z).lo,(j z).hi) = (x,y)
    · exact Submodule.subset_span (mem_image_of_mem (readCut K b c ∘ w)
        (show z ∈ F from mem_filter.mpr ⟨mem_univ _,e⟩))
    have inc : points (j z) ⊆ Set.Icc x y := by rw [← points_eq f.1.le]; exact g.1
    have a := (h (j z) (s z) (hs z)).1
      (generator_mem points K j s w z _ _ ⟨Set.Subset.rfl,le_rfl⟩)
    have eq : readCut K b c (w z) = 0 := vanish K b hc inc e g.2 a
    rw [eq]
    exact S.zero_mem
  apply rank_bound K b F (readCut K b c ∘ w)
  intro i
  obtain ⟨hx,hy⟩ := seg_le.mp (show points (seg x y) ⊆ points (seg x y) from Set.Subset.rfl)
  have v : readCut K b c (row K b x y i) ∈ S :=
    u ((h _ _ (hd.nonneg x y)).2 (mem_row K b hx hy le_rfl i))
  change Pi.basisFun K (Fin b) i ∈ S
  rw [read_row] at v
  by_cases f : c x
  · have ne : ¬c y := fun g => hc.1 (iff_of_true f g)
    simpa [f,ne] using v
  · have a : c y := Classical.byContradiction fun g => hc.1 (iff_of_false f g)
    simpa [f,a] using S.neg_mem v

theorem budget_hits {a : ℝ} {ha : 1 ≤ a} {r : ℕ} (hd : Metric D)
    (h : QuotientBudget points (system D K b) ha r) :
    ∃ E, Hits D E (a*a) ∧ E.card * b ≤ r := by
  obtain ⟨J,fin,j,s,w,cost,hs,sw⟩ := (cost_iff K b hd ha).mp h
  let E := (univ : Finset (V × V)).filter (fun e => Forced D (a*a) e.1 e.2)
  refine ⟨E,fun x y f => .inl (mem_filter.mpr ⟨mem_univ _,f⟩),?_⟩
  let g := fun z => ((j z).lo,(j z).hi)
  have t := sum_le_sum (s := E) (f := fun _ => b)
    (g := fun e => (univ.filter fun z => g z = e).card)
    (fun e he => forced_block K b j s w hd (one_le_mul_of_one_le_of_one_le ha ha)
      hs sw (mem_filter.mp he).2)
  rw [sum_const,smul_eq_mul,sum_card_fiberwise_eq_card_filter univ E g] at t
  exact t.trans ((card_filter_le _ _).trans ((card_univ (α := J)).le.trans cost))

end
end IntervalLink.Linear
