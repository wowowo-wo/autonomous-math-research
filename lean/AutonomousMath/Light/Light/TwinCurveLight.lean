import Light.TwinOpen

namespace Light.Twin
open Set Filter

/-- Only the finitely many points used in a chain have to be compared. -/
theorem finite_chain_support {B : Type*} [MetricSpace B] {S : Set B} {r : ℝ} {a b : B}
    (ch : Chain S r a b) : ∃ T : Set B, T.Finite ∧ T ⊆ S ∧ Chain T r a b := by
  obtain ⟨ha,h⟩ := ch
  induction h with
  | refl => exact ⟨{a},finite_singleton _,singleton_subset_iff.mpr ha,mem_singleton _,.refl⟩
  | @tail x y _ hxy ih =>
    obtain ⟨T,ht,hs,ha',g⟩ := ih
    refine ⟨insert y T,ht.insert _,insert_subset hxy.2 hs,mem_insert_of_mem _ ha',?_⟩
    exact (Relation.ReflTransGen.mono (fun _ _ h => ⟨h.1,mem_insert_of_mem y h.2⟩) _ _ g).tail
      ⟨hxy.1,mem_insert _ _⟩

/-- Pointwise convergence of the rescaled pseudometrics suffices to transport
any fixed finite chain with arbitrarily small slack. -/
theorem chain_lift_eventually {D B : Type*} [MetricSpace D] [MetricSpace B]
    (q : ℕ → B → D) (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) {l : Filter ℕ}
    (hd : ∀ s t, Tendsto (fun n => dist (q n s) (q n t) / r n) l (nhds (dist s t)))
    {T : Set B} {a b : B} {t u : ℝ} (ht : t < u) (ch : Chain T t a b) :
    ∀ᶠ n in l, Chain (q n '' T) (u * r n) (q n a) (q n b) := by
  obtain ⟨ha,g⟩ := ch
  induction g with
  | refl => exact Eventually.of_forall fun n => ⟨mem_image_of_mem _ ha,.refl⟩
  | @tail x y _ hxy ih =>
    filter_upwards [ih,(hd x y).eventually (gt_mem_nhds (hxy.1.trans_lt ht))] with n h hn
    exact ⟨h.1,h.2.tail ⟨(div_le_iff₀ (hr n)).mp (le_of_lt hn),mem_image_of_mem _ hxy.2⟩⟩

/-- The limiting curve retains both original Lipschitz light constants.
The approximating parameterizations need not be continuous. -/
theorem curve_light {D Y Z : Type*} [MetricSpace D] [MetricSpace Y] [MetricSpace Z]
    {C : ℝ} {A : NNReal} {f : D → Y} (hf : LipschitzWith A f) (hc : 0 < C)
    (h : Controls f C) (q : ℕ → Set.Icc (0:ℝ) 1 → D) (r : ℕ → ℝ) (hr : ∀ n, 0 < r n)
    {l : Filter ℕ} [l.NeBot] (v : Set.Icc (0:ℝ) 1 → Z)
    (hd : ∀ s t, Tendsto (fun n => dist (q n s) (q n t) / r n) l (nhds (dist s t)))
    (hi : ∀ s t, Tendsto (fun n => dist (f (q n s)) (f (q n t)) / r n) l
      (nhds (dist (v s) (v t)))) : LipschitzWith A v ∧ Controls v C := by
  constructor
  · apply LipschitzWith.of_dist_le_mul
    intro s t
    apply le_of_tendsto_of_tendsto (hi s t) ((hd s t).const_mul (A:ℝ))
    apply Eventually.of_forall
    intro n
    dsimp
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hf.dist_le_mul _ _) (hr n).le
  intro t ht E hE a b ch
  obtain ⟨T,hT,hS,cT⟩ := finite_chain_support ch
  apply le_of_forall_pos_le_add
  intro ε hε
  let u := t + ε / C
  have hu : t < u := lt_add_of_pos_right _ (by positivity)
  have hu' : C * t + ε = C * u := by
    unfold u
    rw [mul_add,mul_div_cancel₀ _ hc.ne']
  rw [hu']
  refine le_of_tendsto (hd a b) ?_
  have him : ∀ᶠ n in l, ∀ x ∈ T, ∀ y ∈ T, dist (f (q n x)) (f (q n y)) / r n < u := by
    refine hT.eventually_all.mpr fun x hx => hT.eventually_all.mpr fun y hy => ?_
    exact (hi x y).eventually (gt_mem_nhds ((hE _ (hS hx) _ (hS hy)).trans_lt hu))
  filter_upwards [him,chain_lift_eventually q r hr hd hu cT] with n hdiam hn
  have hfin : ∀ x ∈ f '' (q n '' T), ∀ y ∈ f '' (q n '' T), dist x y ≤ u * r n := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩ _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact (div_le_iff₀ (hr n)).mp (hdiam x hx y hy).le
  rw [div_le_iff₀ (hr n),mul_assoc]
  exact h _ (mul_pos (ht.trans hu) (hr n)) _ hfin _ _
    ⟨mem_image_of_mem _ hn.1,Relation.ReflTransGen.mono
      (fun _ _ g => ⟨g.1,mem_image_of_mem _ g.2⟩) _ _ hn.2⟩

end Light.Twin
