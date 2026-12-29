import MergeRanks.Basic

/-!
# Metric recovery from a fixed selection of merge times

We encode a merge time by all its nonnegative threshold tests.
Bounded recovery must distinguish partitions with arbitrarily large
ratios between the two distances. In the other direction a two-edge
path guarantee bounds the ratio between any two compatible metrics.
Taking a scaled pointwise supremum then gives one metric for each
realizable report, as in the simultaneous estimation argument for triples.
-/

namespace MergeRanks
variable {V : Type*}

structure IsMetric (d : V → V → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ d x y
  refl : ∀ x, d x x = 0
  pos : ∀ x y, x ≠ y → 0 < d x y
  symm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z

structure IsUltrametric (d : V → V → ℝ) : Prop extends IsMetric d where
  strong : ∀ x y z, d x z ≤ max (d x y) (d y z)

def threshold (d : V → V → ℝ) (t : ℝ) (x y : V) : Prop := d x y ≤ t

theorem IsMetric.symm_threshold {d : V → V → ℝ} (hd : IsMetric d) (t : ℝ) :
    Symmetric (threshold d t) := by
  intro x y h
  exact (hd.symm y x).le.trans h

variable [DecidableEq V] {k : ℕ} {U : Finset ℕ} {d e : V → V → ℝ}

/-- Equality of the reports, including the identity of each sample. -/
def SameReports (d e : V → V → ℝ) (k : ℕ) (U : Finset ℕ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → Same (threshold d t) (threshold e t) k U

theorem SameReports.symm (h : SameReports d e k U) : SameReports e d k U :=
  fun t ht S hS u hu => (h t ht S hS u hu).symm

theorem SameReports.trans {a : V → V → ℝ} (h : SameReports d e k U)
    (h' : SameReports e a k U) : SameReports d a k U :=
  fun t ht S hS u hu => (h t ht S hS u hu).trans (h' t ht S hS u hu)

/-- Each realizable report admits a single estimate valid for every compatible metric. -/
def Recovers (V : Type*) [DecidableEq V] (k : ℕ) (U : Finset ℕ) (K : ℝ) : Prop :=
  1 ≤ K ∧ ∀ d : V → V → ℝ, IsMetric d →
    ∃ m : V → V → ℝ, IsMetric m ∧ ∀ e, IsMetric e → SameReports d e k U →
      ∀ x y, e x y ≤ K * m x y ∧ m x y ≤ K * e x y

def BoundedRecovery (V : Type*) [DecidableEq V] (k : ℕ) (U : Finset ℕ) : Prop :=
  ∃ K, Recovers V k U K

theorem Recovers.ratio {K : ℝ} (hr : Recovers V k U K) (hd : IsMetric d)
    (he : IsMetric e) (same : SameReports d e k U) (x y : V) :
    d x y ≤ K^2 * e x y := by
  obtain ⟨m, _, hm⟩ := hr.2 d hd
  rw [sq, mul_assoc]
  exact (hm d hd (fun _ _ _ _ _ _ => Iff.rfl) x y).1.trans
    (mul_le_mul_of_nonneg_left (hm e he same x y).2 (zero_le_one.trans hr.1))

/-! ## Partition metrics -/

/-- Distance one inside a part and distance L across parts. -/
noncomputable def partitionMetric (f : V → V) (L : ℝ) (x y : V) : ℝ :=
  if x = y then 0 else if f x = f y then 1 else L

theorem partition_ultra (f : V → V) {L : ℝ} (hL : 1 ≤ L) :
    IsUltrametric (partitionMetric f L) := by
  have hn (x y) : 0 ≤ partitionMetric f L x y := by
    unfold partitionMetric
    split_ifs <;> linarith
  have hs (x y z) :
      partitionMetric f L x z ≤ max (partitionMetric f L x y) (partitionMetric f L y z) := by
    by_cases hxy : x = y
    · subst y
      exact le_max_right _ _
    by_cases hyz : y = z
    · subst z
      exact le_max_left _ _
    rw [le_max_iff]
    by_cases hxz : x = z
    · left
      simpa [partitionMetric, hxz] using hn x y
    simp only [partitionMetric, ite_eq_right hxy, ite_eq_right hyz, ite_eq_right hxz]
    split_ifs <;> grind
  refine ⟨⟨hn, ?_, ?_, ?_, ?_⟩, hs⟩
  · intro x
    simp [partitionMetric]
  · intro x y h
    simp only [partitionMetric, ite_eq_right h]
    split <;> linarith
  · intro x y
    simp [partitionMetric, eq_comm]
  · intro x y z
    exact (hs x y z).trans (max_le (le_add_of_nonneg_right (hn _ _))
      (le_add_of_nonneg_left (hn _ _)))

/-- A stable coloring of the partition graph factors through the given coloring on S. -/
private theorem partition_few (f : V → V) (S : Finset V) (u : ℕ) :
    Few (fun x y => f x = f y) S u ↔ (S.image f).card ≤ u := by
  classical
  refine ⟨fun h => h f (fun _ _ _ _ hxy => hxy), ?_⟩
  intro h g hg
  let p (a : V) := ∃ x ∈ S, f x = a
  let b (a : V) := if e : p a then g (Classical.choose e) else a
  apply le_trans _ h
  apply Finset.card_le_card_of_surjOn b
  intro a ha
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
  refine ⟨f x, Finset.mem_image_of_mem _ hx, ?_⟩
  have e : p (f x) := ⟨x, hx, rfl⟩
  dsimp [b]
  rw [dite_eq_left e]
  exact hg _ (Classical.choose_spec e).1 _ hx (Classical.choose_spec e).2

theorem partition_same (f g : V → V) {L : ℝ} (hL : 1 ≤ L)
    (h : ∀ S : Finset V, S.card = k → ∀ u ∈ U,
      ((S.image f).card ≤ u ↔ (S.image g).card ≤ u)) :
    SameReports (partitionMetric f L) (partitionMetric g L) k U := by
  intro t ht S hS u hu
  by_cases h₁ : t < 1
  · have h₂ := h₁.trans_le hL
    have e : threshold (partitionMetric f L) t = threshold (partitionMetric g L) t := by
      funext x y
      unfold threshold partitionMetric
      split_ifs <;> grind
    rw [e]
  by_cases h₂ : L ≤ t
  · have e : threshold (partitionMetric f L) t = threshold (partitionMetric g L) t := by
      funext x y
      unfold threshold partitionMetric
      split_ifs <;> grind
    rw [e]
  have mid (a : V → V) :
      threshold (partitionMetric a L) t = fun x y => a x = a y := by
    funext x y
    by_cases e : x = y
    · simp [threshold, partitionMetric, e, ht]
    unfold threshold partitionMetric
    split_ifs <;> grind
  rw [mid f, mid g, partition_few, partition_few]
  exact h S hS u hu

theorem BoundedRecovery.separates (hb : BoundedRecovery V k U) : Separates V k U := by
  obtain ⟨K, hr⟩ := hb
  let L := K^2 + 1
  have hL : 1 ≤ L := by unfold L; linarith [sq_nonneg K]
  intro f g h x y
  have same := partition_same f g hL h
  have mf := (partition_ultra f hL).toIsMetric
  have mg := (partition_ultra g hL).toIsMetric
  by_cases e : x = y
  · simp [e]
  constructor
  · intro h₁
    by_contra h₂
    have r := hr.ratio mg mf same.symm x y
    simp only [partitionMetric, ite_eq_right e, ite_eq_right h₂, ite_eq_left h₁, L, mul_one] at r
    linarith
  · intro h₂
    by_contra h₁
    have r := hr.ratio mf mg same x y
    simp only [partitionMetric, ite_eq_right e, ite_eq_right h₁, ite_eq_left h₂, L, mul_one] at r
    linarith

/-! ## Recovering from the graph square property -/

/-- Apply the tests at exactly the distance of the queried pair. -/
theorem Square.two_step (sq : Square V k U) (hd : IsMetric d) (he : IsMetric e)
    (same : SameReports d e k U) (x y : V) :
    e x y ≤ d x y ∨ ∃ z, e x z ≤ d x y ∧ e z y ≤ d x y := by
  by_cases h : x = y
  · left
    subst y
    rw [he.refl, hd.refl]
  exact sq _ _ (hd.symm_threshold _) (he.symm_threshold _)
    (same (d x y) (hd.nonneg x y)) x y h le_rfl

theorem Square.factor_two (sq : Square V k U) (hd : IsMetric d) (he : IsMetric e)
    (same : SameReports d e k U) (x y : V) : e x y ≤ 2 * d x y := by
  rcases sq.two_step hd he same x y with h | ⟨z, hx, hy⟩
  · linarith only [h, hd.nonneg x y]
  · rw [two_mul]
    exact (he.triangle _ _ _).trans (add_le_add hx hy)

theorem Square.ultra_le (sq : Square V k U) (hd : IsMetric d) (he : IsUltrametric e)
    (same : SameReports d e k U) (x y : V) : e x y ≤ d x y := by
  rcases sq.two_step hd he.toIsMetric same x y with h | ⟨z, hx, hy⟩
  · exact h
  · exact (he.strong _ _ _).trans (max_le hx hy)

theorem Square.ultra_exact (sq : Square V k U) (hd : IsUltrametric d)
    (he : IsUltrametric e) (same : SameReports d e k U) : d = e := by
  funext x y
  exact le_antisymm (sq.ultra_le he.toIsMetric hd same.symm x y)
    (sq.ultra_le hd.toIsMetric he same x y)

omit [DecidableEq V] in
private theorem divide_metric (hd : IsMetric d) {K : ℝ} (hK : 0 < K) :
    IsMetric (fun x y => d x y / K) := by
  refine ⟨fun x y => div_nonneg (hd.nonneg x y) hK.le, fun x => by rw [hd.refl, zero_div],
    fun x y n => div_pos (hd.pos x y n) hK, fun x y => by rw [hd.symm x y], ?_⟩
  intro x y z
  rw [← add_div]
  exact div_le_div_of_nonneg_right (hd.triangle x y z) hK.le

omit [DecidableEq V] in
private theorem sup_metric {I : Type*} [Nonempty I] (a : I → V → V → ℝ)
    (ha : ∀ i, IsMetric (a i)) (bd : ∀ x y, BddAbove (Set.range fun i => a i x y)) :
    IsMetric (fun x y => ⨆ i, a i x y) := by
  have le (i : I) (x y : V) : a i x y ≤ ⨆ j, a j x y := le_ciSup (bd x y) i
  obtain ⟨i⟩ := ‹Nonempty I›
  refine ⟨fun x y => ((ha i).nonneg x y).trans (le i x y), ?_,
    fun x y n => ((ha i).pos x y n).trans_le (le i x y), ?_, ?_⟩
  · intro x
    exact le_antisymm (ciSup_le fun j => ((ha j).refl x).le)
      (((ha i).refl x).ge.trans (le i x x))
  · intro x y
    exact congrArg iSup (funext fun j => (ha j).symm x y)
  intro x y z
  exact ciSup_le fun j => ((ha j).triangle x y z).trans (add_le_add (le j x y) (le j y z))

/-- A single estimate for all the metrics that yield the prescribed tests. -/
theorem Square.recovers (sq : Square V k U) {K : ℝ} (hK : Real.sqrt 2 ≤ K) :
    Recovers V k U K := by
  have ho : 1 ≤ K := (Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 2)).trans hK
  have hp : 0 < K := zero_lt_one.trans_le ho
  have hsq : 2 ≤ K * K := by
    rw [← Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_self_le_mul_self (Real.sqrt_nonneg _) hK
  refine ⟨ho, ?_⟩
  intro d hd
  let I := {e : V → V → ℝ // IsMetric e ∧ SameReports d e k U}
  let i₀ : I := ⟨d, hd, fun _ _ _ _ _ _ => Iff.rfl⟩
  have : Nonempty I := ⟨i₀⟩
  let a (i : I) (x y : V) := i.val x y / K
  have upper (i j : I) (x y : V) : a i x y ≤ K * j.val x y := by
    apply (div_le_iff₀' hp).mpr
    rw [← mul_assoc]
    exact (sq.factor_two j.property.1 i.property.1
      (j.property.2.symm.trans i.property.2) x y).trans
        (mul_le_mul_of_nonneg_right hsq (j.property.1.nonneg x y))
  have bd (x y : V) : BddAbove (Set.range fun i => a i x y) :=
    ⟨K * i₀.val x y, Set.forall_mem_range.mpr fun i => upper i i₀ x y⟩
  refine ⟨_, sup_metric a (fun i => divide_metric i.property.1 hp) bd, ?_⟩
  intro e he hs x y
  let j : I := ⟨e, he, hs⟩
  exact ⟨(div_le_iff₀' hp).mp (le_ciSup (bd x y) j), ciSup_le fun i => upper i j x y⟩

theorem Square.recovers_sqrt_two (sq : Square V k U) : Recovers V k U (Real.sqrt 2) :=
  sq.recovers le_rfl

theorem Square.bounded (sq : Square V k U) : BoundedRecovery V k U :=
  ⟨Real.sqrt 2, sq.recovers_sqrt_two⟩

/-! ## A common report with a twofold ambiguity -/

/-- Increase a single distance of the unit equilateral metric to two. -/
noncomputable def raised (a b x y : V) : ℝ :=
  if x = y then 0 else if (x = a ∧ y = b) ∨ (x = b ∧ y = a) then 2 else 1

theorem raised_metric (a b : V) : IsMetric (raised a b) := by
  have lo (x y : V) (n : x ≠ y) : 1 ≤ raised a b x y := by
    unfold raised
    split_ifs <;> grind
  have hi (x y : V) : raised a b x y ≤ 2 := by
    unfold raised
    split_ifs <;> norm_num
  constructor
  · intro x y
    unfold raised
    split_ifs <;> norm_num
  · intro x
    simp [raised]
  · intro x y n
    exact zero_lt_one.trans_le (lo x y n)
  · intro x y
    unfold raised
    split_ifs <;> grind
  intro x y z
  by_cases a₁ : x = y
  · subst y
    simp [raised]
  by_cases a₂ : y = z
  · subst z
    simp [raised]
  linarith only [lo x y a₁, lo y z a₂, hi x z]

/-- Every sample of size at least three has a witness outside the exceptional pair. -/
theorem raised_same (a b : V) (hk : 3 ≤ k) :
    SameReports (raised a b) (partitionMetric id 1) k U := by
  intro t _ S hS u _
  have ex : ∃ z ∈ S, z ∉ ({a,b} : Finset V) := by
    by_contra! h
    have hle : S ⊆ ({a,b} : Finset V) := h
    have hl := Finset.card_le_card hle
    have h₂ : ({a,b} : Finset V).card ≤ 2 := by
      simpa using Finset.card_insert_le a ({b} : Finset V)
    omega
  obtain ⟨z, hz, ne⟩ := ex
  simp only [Finset.mem_insert, Finset.mem_singleton] at ne
  have le (x : V) : raised a b x z ≤ 1 := by
    unfold raised
    split_ifs <;> grind
  constructor
  · intro h f hf
    apply h f
    intro x hx y hy he
    apply hf x hx y hy
    apply le_trans _ he
    simp only [partitionMetric, ite_self, raised]
    split_ifs <;> norm_num
  intro h f hf
  apply h f
  intro x hx y hy he
  by_cases n : x = y
  · rw [n]
  have ht : 1 ≤ t := by simpa [threshold, partitionMetric, n] using he
  exact (hf x hx z hz ((le x).trans ht)).trans (hf y hy z hz ((le y).trans ht)).symm

theorem Recovers.lower [Fintype V] (hk : 3 ≤ k) (hn : k ≤ Fintype.card V)
    {K : ℝ} (r : Recovers V k U K) : Real.sqrt 2 ≤ K := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a,b,n⟩ := exists_pair_ne V
  have h := r.ratio (raised_metric a b) (partition_ultra id (le_refl (1 : ℝ))).toIsMetric
    (raised_same a b hk) a b
  have hsq : (2 : ℝ) ≤ K^2 := by simpa [raised, partitionMetric, n] using h
  exact (Real.sqrt_le_iff.mpr ⟨zero_le_one.trans r.1, hsq⟩)

theorem Square.optimum [Fintype V] (hk : 3 ≤ k) (hn : k ≤ Fintype.card V)
    (sq : Square V k U) (K : ℝ) : Recovers V k U K ↔ Real.sqrt 2 ≤ K :=
  ⟨Recovers.lower hk hn, sq.recovers⟩

end MergeRanks
