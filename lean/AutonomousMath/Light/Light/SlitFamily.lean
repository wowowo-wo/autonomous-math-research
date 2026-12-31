import Light.SlitLayout

namespace Light.Slit
open Set

variable {X ι : Type*} [MetricSpace X] {mesh a b u v w : ℝ} {T : Set (ℝ × ℝ)}

theorem Layout.extend (l : Layout mesh a b w T) (hu : u ≤ a) (hv : b ≤ v) :
    Layout mesh u v w T := by
  induction l generalizing u v with
  | cell left width right fine =>
    exact .cell (hu.trans_lt left) width (right.trans_le hv) fine
  | join _ _ il ir => exact .join (il hu le_rfl) (ir le_rfl hv)

theorem clearance (g : ι → ℝ → X) (con : ∀ i, Continuous (g i))
    (I : ι → Set ℝ) (compact : ∀ i, IsCompact (I i))
    (dis : ∀ i j, i ≠ j → ∀ s ∈ I i, ∀ t ∈ I j, g i s ≠ g j t)
    (K : Set (ι × ι)) (fin : K.Finite) :
    ∃ d : ℝ, 0 < d ∧ ∀ p ∈ K, p.1 ≠ p.2 →
      ∀ s ∈ I p.1, ∀ t ∈ I p.2, d ≤ dist (g p.1 s) (g p.2 t) := by
  induction K, fin using Set.Finite.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert p K _ _ ih =>
    obtain ⟨d,hd,prev⟩ := ih
    by_cases eq : p.1 = p.2
    · refine ⟨d,hd,?_⟩
      rintro q (rfl|hq) ne
      · contradiction
      · exact prev q hq ne
    have sep : ∀ q ∈ (I p.1 ×ˢ I p.2), 0 < dist (g p.1 q.1) (g p.2 q.2) :=
      fun q h => dist_pos.mpr (dis _ _ eq _ h.1 _ h.2)
    obtain ⟨e,he,le⟩ := ((compact p.1).prod (compact p.2)).exists_forall_le'
      (((con p.1).comp continuous_fst).dist ((con p.2).comp continuous_snd)).continuousOn sep
    refine ⟨min d e,lt_min hd he,?_⟩
    rintro q (rfl|hq) ne s hs t ht
    · exact (min_le_right _ _).trans (le (s,t) ⟨hs,ht⟩)
    · exact (min_le_left _ _).trans (prev q hq ne s hs t ht)

/-- Choose all cuts at once. In addition to avoiding arbitrary finite sets
of parameters in each open leg, intervals on different legs have disjoint
closed mesh-neighborhoods, even when the original legs share endpoints. -/
theorem simultaneous [Finite ι] (g : ι → ℝ → X) (L : ι → ℝ)
    (con : ∀ i, Continuous (g i)) (pos : ∀ i, 0 < L i)
    (dis : ∀ i j, i ≠ j → ∀ s ∈ Ioo 0 (L i), ∀ t ∈ Ioo 0 (L j), g i s ≠ g j t)
    (F : ι → Set ℝ) (fin : ∀ i, (F i).Finite)
    {r B : ℝ} (hr : 0 < r) (lt : r < 1) (cap : 0 < B) :
    ∃ (m : ℝ) (cuts : ι → Set (ℝ × ℝ)), 0 < m ∧ m ≤ B ∧
      (∀ i, Layout m 0 (L i) (r*L i) (cuts i) ∧ Avoids (cuts i) (F i)) ∧
      ∀ i j, i ≠ j → ∀ p ∈ cuts i, ∀ q ∈ cuts j, ∀ s ∈ Icc p.1 p.2,
        ∀ t ∈ Icc q.1 q.2, 2*m < dist (g i s) (g j t) := by
  let h := (1+r)/2
  have hh : 0 < h := by unfold h; linarith
  have hb : h < 1 := by unfold h;linarith
  let a := fun i => (1-h)*L i/2
  let b := fun i => L i-a i
  have left (i) : 0 < a i := half_pos (mul_pos (sub_pos.mpr hb) (pos i))
  have right (i) : b i < L i := sub_lt_self _ (left i)
  have len (i) : b i-a i = h*L i := by unfold b a; ring
  have inner (i) : Icc (a i) (b i) ⊆ Ioo 0 (L i) :=
    fun _ z => ⟨(left i).trans_le z.1,z.2.trans_lt (right i)⟩
  obtain ⟨d,hd,sep⟩ := clearance g con (fun i => Icc (a i) (b i))
    (fun _ => isCompact_Icc)
    (fun i j ne s hs t ht => dis i j ne s (inner _ hs) t (inner _ ht)) univ finite_univ
  let m := min B (d/3)
  have hm : 0 < m := lt_min cap (by positivity)
  have sm : 2*m < d := by linarith [show m ≤ d/3 from min_le_right _ _]
  have hr' : r/h < 1 := (div_lt_one hh).mpr (by unfold h;linarith)
  have get (i) : ∃ U, Layout m (a i) (b i) (r*L i) U ∧ Avoids U (F i) := by
    have e : a i < b i := sub_pos.mp ((len i).symm ▸ (mul_pos hh (pos i)))
    rw [show r*L i = r/h*(b i-a i) by rw [len];field_simp]
    exact subdivision (div_pos hr hh) hr' hm e (fin i)
  choose cuts lay avoid using get
  refine ⟨m,cuts,hm,min_le_left _ _,fun i => ⟨(lay i).extend (left i).le (right i).le,
    avoid i⟩,?_⟩
  intro i j ne p hp q hq s hs t ht
  have su : s ∈ Icc (a i) (b i) :=
    ⟨(lay i |>.internal p hp).1.le.trans hs.1, hs.2.trans (lay i |>.internal p hp).2.2.1.le⟩
  have tu : t ∈ Icc (a j) (b j) :=
    ⟨(lay j |>.internal q hq).1.le.trans ht.1, ht.2.trans (lay j |>.internal q hq).2.2.1.le⟩
  exact sm.trans_le (sep (i,j) (mem_univ _) ne s su t tu)

end Light.Slit
