import MergeRanks.Metric
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod

/-!
# Real-valued reports and estimators

On a sample of size k, the least threshold giving at most u components
is a positive distance in the sample whenever 1 ≤ u < k. Thus equality
of the threshold tests is equivalent to equality of the selected times.
We also pass from estimates for each realizable report to an estimator
defined on all numerical inputs, with arbitrary behavior off that domain.
-/

namespace MergeRanks
open Finset
variable {V : Type*} [DecidableEq V] {d e : V → V → ℝ} {S : Finset V} {k u : ℕ}
  {U : Finset ℕ}

noncomputable def mergeTime (d : V → V → ℝ) (S : Finset V) (u : ℕ) : ℝ :=
  sInf {t | 0 ≤ t ∧ Few (threshold d t) S u}

private theorem few_transfer {r t : ℝ} (h : Few (threshold d r) S u)
    (inc : ∀ x ∈ S, ∀ y ∈ S, d x y ≤ r → d x y ≤ t) : Few (threshold d t) S u := by
  intro f hf
  exact h f (fun x hx y hy e => hf x hx y hy (inc x hx y hy e))

/-- An admissible rank changes at an actual pairwise distance in the sample. -/
theorem mergeTime_least (hd : IsMetric d) (hu : 1 ≤ u) (hs : u < S.card) :
    IsLeast {t | 0 ≤ t ∧ Few (threshold d t) S u} (mergeTime d S u) ∧
      ∃ x ∈ S, ∃ y ∈ S, d x y = mergeTime d S u := by
  classical
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < S.card by omega)
  let D := (S ×ˢ S).image (fun p => d p.1 p.2)
  have mem (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ S) : d x y ∈ D :=
    mem_image.mpr ⟨(x,y), mem_product.mpr ⟨hx,hy⟩, rfl⟩
  have zero : 0 ∈ D := hd.refl a ▸ mem a ha a ha
  have ne : D.Nonempty := ⟨0,zero⟩
  have top : Few (threshold d (D.max' ne)) S u := by
    intro f hf
    have sub : S.image f ⊆ {f a} := by
      intro b hb
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
      exact mem_singleton.mpr (hf _ hx _ ha (D.le_max' _ (mem x hx a ha)))
    exact (card_le_card sub).trans (by simpa)
  let A := D.filter (fun t => Few (threshold d t) S u)
  have nonempty : A.Nonempty :=
    ⟨D.max' ne, mem_filter.mpr ⟨max'_mem D ne, top⟩⟩
  let m := A.min' nonempty
  have member : m ∈ A := min'_mem A nonempty
  obtain ⟨hm,ok⟩ := mem_filter.mp member
  obtain ⟨⟨x,y⟩,hmxy,heq⟩ := mem_image.mp hm
  obtain ⟨hx,hy⟩ := mem_product.mp hmxy
  change d x y = m at heq
  have least : IsLeast {t | 0 ≤ t ∧ Few (threshold d t) S u} m := by
    refine ⟨⟨(hd.nonneg _ _).trans heq.le,ok⟩, ?_⟩
    intro t ht
    let B := D.filter (· ≤ t)
    have hB : B.Nonempty := ⟨0, mem_filter.mpr ⟨zero,ht.1⟩⟩
    have test : Few (threshold d (B.max' hB)) S u :=
      few_transfer ht.2 fun i hi j hj hij =>
        B.le_max' _ (mem_filter.mpr ⟨mem _ hi _ hj,hij⟩)
    obtain ⟨hD,hle⟩ := mem_filter.mp (max'_mem B hB)
    exact (A.min'_le _ (mem_filter.mpr ⟨hD,test⟩)).trans hle
  unfold mergeTime
  rw [least.csInf_eq]
  exact ⟨least,x,hx,y,hy,heq⟩

theorem mergeTime_pos (hd : IsMetric d) (hu : 1 ≤ u) (hs : u < S.card) :
    0 < mergeTime d S u := by
  have h := (mergeTime_least hd hu hs).1.1
  by_contra! hle
  have stable : Stable (threshold d (mergeTime d S u)) S id := by
    intro x _ y _ hxy
    by_contra n
    exact (hd.pos x y n).not_ge (le_trans hxy hle)
  exact hs.not_ge (by simpa using h.2 id stable)

theorem mergeTime_le_iff (hd : IsMetric d) (hu : 1 ≤ u) (hs : u < S.card)
    {t : ℝ} (ht : 0 ≤ t) : mergeTime d S u ≤ t ↔ Few (threshold d t) S u := by
  have h := (mergeTime_least hd hu hs).1
  exact ⟨fun hle => few_transfer h.1.2 fun _ _ _ _ hxy => hxy.trans hle,
    fun hf => h.2 ⟨ht,hf⟩⟩

theorem sameReports_iff (hd : IsMetric d) (he : IsMetric e)
    (hu : ∀ u ∈ U, 1 ≤ u ∧ u < k) :
    SameReports d e k U ↔ ∀ S : Finset V, S.card = k → ∀ u ∈ U,
      mergeTime d S u = mergeTime e S u := by
  constructor
  · intro h S hS u hm
    obtain ⟨lo,hi⟩ := hu u hm
    rw [← hS] at hi
    have a := (mergeTime_least hd lo hi).1
    have b := (mergeTime_least he lo hi).1
    exact le_antisymm (a.2 ⟨b.1.1, (h _ b.1.1 _ hS _ hm).mpr b.1.2⟩)
      (b.2 ⟨a.1.1, (h _ a.1.1 _ hS _ hm).mp a.1.2⟩)
  · intro h t ht S hS u hm
    obtain ⟨lo,hi⟩ := hu u hm
    rw [← hS] at hi
    rw [← mergeTime_le_iff hd lo hi ht, ← mergeTime_le_iff he lo hi ht, h _ hS _ hm]


/-- The estimator receives numbers only. It has no access to a choice of compatible metric. -/
def HasEstimator (V : Type*) [DecidableEq V] (k : ℕ) (U : Finset ℕ) (K : ℝ) : Prop :=
  1 ≤ K ∧ ∃ A : (Finset V → ℕ → ℝ) → V → V → ℝ, (∀ T, IsMetric (A T)) ∧
    ∀ T d, IsMetric d → (∀ S : Finset V, S.card = k → ∀ u ∈ U, T S u = mergeTime d S u) →
      ∀ x y, d x y ≤ K * A T x y ∧ A T x y ≤ K * d x y

theorem recovers_iff_estimator (hu : ∀ u ∈ U, 1 ≤ u ∧ u < k) (K : ℝ) :
    Recovers V k U K ↔ HasEstimator V k U K := by
  constructor
  · intro hr
    let Fits (T : Finset V → ℕ → ℝ) (d : V → V → ℝ) :=
      ∀ S : Finset V, S.card = k → ∀ u ∈ U, T S u = mergeTime d S u
    have pointwise (T) : ∃ m : V → V → ℝ, IsMetric m ∧ ∀ d, IsMetric d → Fits T d →
        ∀ x y, d x y ≤ K * m x y ∧ m x y ≤ K * d x y := by
      by_cases ex : ∃ d, IsMetric d ∧ Fits T d
      · obtain ⟨d,hd,hT⟩ := ex
        obtain ⟨m,hm,acc⟩ := hr.2 d hd
        refine ⟨m,hm,?_⟩
        intro e he heT
        apply acc _ he
        exact (sameReports_iff hd he hu).mpr fun S hS u hm =>
          (hT S hS u hm).symm.trans (heT S hS u hm)
      · exact ⟨_, (partition_ultra id (le_refl (1 : ℝ))).toIsMetric,
          fun d hd hT => (ex ⟨d,hd,hT⟩).elim⟩
    choose A hA hacc using pointwise
    exact ⟨hr.1,A,hA,hacc⟩
  · rintro ⟨hK,A,hA,hacc⟩
    refine ⟨hK, ?_⟩
    intro d hd
    exact ⟨A (mergeTime d), hA _, fun e he same =>
      hacc _ e he ((sameReports_iff hd he hu).mp same)⟩

/-- Exact determination on binary partition ultrametrics already suffices. -/
theorem separates_of_binary_exact (exactness : ∀ f g : V → V,
    SameReports (partitionMetric f 2) (partitionMetric g 2) k U →
      partitionMetric f 2 = partitionMetric g 2) :
    Separates V k U := by
  intro f g h x y
  have two : (1 : ℝ) ≤ 2 := by norm_num
  have equal := congrFun (congrFun (exactness f g (partition_same f g two h)) x) y
  by_cases n : x = y
  · simp [n]
  simp only [partitionMetric, ite_eq_right n] at equal
  split_ifs at equal <;> grind

theorem separates_of_ultra_exact (exactness : ∀ d e : V → V → ℝ,
    IsUltrametric d → IsUltrametric e → SameReports d e k U → d = e) :
    Separates V k U :=
  separates_of_binary_exact fun f g =>
    exactness _ _ (partition_ultra f (by norm_num)) (partition_ultra g (by norm_num))

end MergeRanks
