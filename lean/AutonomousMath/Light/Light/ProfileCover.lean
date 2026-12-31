import Light.RadialLength

namespace Light.Sharp
open MeasureTheory Metric
open scoped ENNReal

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

theorem pack_cover (g : Interpolates X) (S U : Set X) {s B : ℝ} (hs : 0 < s)
    (hb : 0 ≤ B) (hu : ∀ x ∈ S, ball x s ⊆ U) (hd : ∀ x : X, ∃ y, s ≤ dist x y)
    (hm : Measure.hausdorffMeasure 1 U ≤ ENNReal.ofReal (B*s)) :
    ∃ n : ℕ, (n:ℝ) ≤ B ∧ ∃ f : Fin n → X, ∀ x ∈ S, ∃ i, dist x (f i) ≤ 2*s := by
  classical
  let good (T : Finset X) := (∀ x ∈ T, x ∈ S) ∧ ∀ x ∈ T, ∀ y ∈ T, dist x y ≤ 2*s → x = y
  have bound (T : Finset X) (hT : good T) : (T.card:ℝ) ≤ B := by
    let b (i : T) := ball (i:X) s
    have hdis : Pairwise (Function.onFun Disjoint b) := by
      intro i j hij
      apply Set.disjoint_left.mpr
      intro x hx hy
      change dist x i.val < s at hx
      change dist x j.val < s at hy
      exact hij (Subtype.ext (hT.2 _ i.property _ j.property
        (by linarith [dist_triangle_left i.val j.val x])))
    have hsub : (⋃ i : T, b i) ⊆ U :=
      Set.iUnion_subset fun i => hu _ (hT.1 _ i.property)
    have hh := (measure_mono hsub).trans hm
    rw [measure_iUnion hdis (fun _ => measurableSet_ball),tsum_fintype] at hh
    have hlo (i : T) : ENNReal.ofReal s ≤ Measure.hausdorffMeasure 1 (b i) := by
      obtain ⟨_,h⟩ := hd i.val
      exact ball_length g h
    have he : ENNReal.ofReal ((T.card:ℝ)*s) ≤ ENNReal.ofReal (B*s) := by
      apply le_trans _ hh
      simpa [ENNReal.ofReal_mul (Nat.cast_nonneg _)] using
        Finset.sum_le_sum (s := Finset.univ) (fun i _ => hlo i)
    exact le_of_mul_le_mul_right ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp he) hs
  let P (n : ℕ) := ∃ T : Finset X, good T ∧ T.card = n
  have h0 : P 0 := ⟨∅,by simp [good]⟩
  obtain ⟨T,hT,he⟩ := Nat.findGreatest_spec (Nat.zero_le ⌊B⌋₊) h0
  refine ⟨T.card,bound T hT,fun i => (T.equivFin.symm i).val,?_⟩
  intro x hx
  by_contra! hn
  have hl (y : X) (hy : y ∈ T) : 2*s < dist x y := by
    simpa using hn (T.equivFin ⟨y,hy⟩)
  have hne : x ∉ T := fun h => by have := hl x h; rw [dist_self] at this; linarith
  have hg : good (insert x T) := by
    constructor
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl|h
      · exact hx
      exact hT.1 _ h
    intro a ha b hb' hab
    rcases Finset.mem_insert.mp ha with rfl|h
    · rcases Finset.mem_insert.mp hb' with rfl|h'
      · rfl
      exact ((hl _ h').not_ge hab).elim
    rcases Finset.mem_insert.mp hb' with rfl|h'
    · rw [dist_comm] at hab
      exact ((hl _ h).not_ge hab).elim
    exact hT.2 _ h _ h' hab
  have hh := Nat.le_findGreatest (Nat.le_floor (bound _ hg))
    (show P (insert x T).card from ⟨_,hg,rfl⟩)
  rw [Finset.card_insert_of_notMem hne,← he] at hh
  omega

end Light.Sharp
