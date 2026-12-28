import FlowPacking
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# A finite vertex test for greedy selection

The inequalities consist of the current tests and nonnegativity.
If a demand violates a new test, a maximizing vertex violates it too.
An ordered list of as many tight rows as there are coordinates determines
that vertex uniquely. The list count bounds the number of linear systems
to inspect. The final section proves rationality of the solutions when
the given rows are rational. The enumeration uses classical choice and
does not estimate bit complexity.
-/

noncomputable section
namespace FlowVertex

open Module Filter FlowPacking
open scoped Topology

variable {D I : Type*} [Fintype D]

/-- A linear objective in the coordinates used for the packing theorem. -/
def form (r : D → ℝ) : Dual ℝ (D → ℝ) where
  toFun x := pair x r
  map_add' x y := by simp [pair,add_mul,Finset.sum_add_distrib]
  map_smul' c x := by simp [pair,Finset.mul_sum,mul_assoc]

/-- Maximize first, then take an extreme point of the exposed face. -/
theorem extreme_max {P : Set (D → ℝ)} (hc : IsCompact P) (hne : P.Nonempty)
    (r : D → ℝ) : ∃ x ∈ P.extremePoints ℝ, ∀ y ∈ P, pair y r ≤ pair x r := by
  let l := (form r).toContinuousLinearMap
  let F := {x ∈ P | ∀ y ∈ P, l y ≤ l x}
  have h : IsExposed ℝ P F := fun _ => ⟨l,rfl⟩
  obtain ⟨z,hz,hm⟩ := hc.exists_isMaxOn hne l.continuous.continuousOn
  obtain ⟨x,hx⟩ := (h.isCompact hc).extremePoints_nonempty ⟨z,hz,hm⟩
  exact ⟨x,h.isExtreme.extremePoints_subset_extremePoints hx,hx.1.2⟩

section Rows

variable (L : I → Dual ℝ (D → ℝ)) (b : I → ℝ)

def region := {x : D → ℝ | ∀ i, L i x ≤ b i}

abbrev active (x : D → ℝ) := {i : I // L i x = b i}

variable [Finite I] {L b} {x : D → ℝ}

omit [Fintype D] in
/-- Both signs of a sufficiently small perturbation preserve feasibility
if the perturbation vanishes on all tight rows. -/
theorem feasible_motion (hx : x ∈ region L b) (v : D → ℝ)
    (hv : ∀ i, L i x = b i → L i v = 0) :
    ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ region L b := by
  apply eventually_all.mpr
  intro i
  simp only [map_add, map_smul, smul_eq_mul]
  rcases (hx i).eq_or_lt with he | he
  · simp [hv i he,he]
  · have h : ContinuousAt (fun t : ℝ => L i x + t * L i v) 0 :=
      continuousAt_const.add (continuousAt_id.mul continuousAt_const)
    have hl := h.eventually_lt (continuousAt_const (y := b i)) (by simpa using he)
    exact hl.mono fun _ ht => ht.le

omit [Fintype D] in
/-- No nonzero motion can preserve all the equalities at an extreme point. -/
theorem extreme_motion (hx : x ∈ (region L b).extremePoints ℝ) (v : D → ℝ)
    (hv : ∀ i, L i x = b i → L i v = 0) : v = 0 := by
  have hp := feasible_motion hx.1 v hv
  have hn := feasible_motion hx.1 (-v) (by intro i hi; rw [map_neg,hv i hi,neg_zero])
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hp,hn⟩ := (ht.and ((hp.and hn).filter_mono nhdsWithin_le_nhds)).exists
  have he := hx.2 hp hn (by
    refine ⟨(1:ℝ)/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    funext d
    simp only [Pi.add_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul]
    ring)
  have hz : t • v = 0 := add_left_cancel (he.trans (add_zero x).symm)
  exact (smul_eq_zero.mp hz).resolve_left ht.ne'

/-- Tight constraints span the entire dual space. -/
theorem span_active (hx : x ∈ (region L b).extremePoints ℝ) :
    Submodule.span ℝ (Set.range (fun i : active L b x => L i.val)) = ⊤ := by
  let W := Submodule.span ℝ (Set.range (fun i : active L b x => L i.val))
  have hw : W.dualCoannihilator = ⊥ := by
    apply eq_bot_iff.mpr
    intro v hv
    change v = 0
    apply extreme_motion hx
    intro i hi
    exact (Submodule.mem_dualCoannihilator v).mp hv (L i)
      (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩)
  exact (Subspace.dualCoannihilator_dualAnnihilator_eq (W := W)).symm.trans
    (by rw [hw,Submodule.dualAnnihilator_bot])

omit [Finite I] [Fintype D] in
/-- A solution is unique as soon as the selected rows span the dual. -/
theorem unique_of_span {c : D → I} (hspan : Submodule.span ℝ (Set.range (L ∘ c)) = ⊤)
    (hx : ∀ i, L (c i) x = b (c i)) (z : D → ℝ) :
    (∀ i, L (c i) z = b (c i)) ↔ z = x := by
  refine ⟨fun hz => ?_,fun he => he.symm ▸ hx⟩
  have hk : Submodule.span ℝ (Set.range (L ∘ c)) ≤
      LinearMap.ker (Dual.eval ℝ (D → ℝ) (z-x)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change L (c i) (z-x) = 0
    rw [map_sub,hz,hx,sub_self]
  rw [hspan] at hk
  funext i
  have h : (LinearMap.proj i : Dual ℝ (D → ℝ)) ∈
      LinearMap.ker (Dual.eval ℝ (D → ℝ) (z-x)) := hk Submodule.mem_top
  exact sub_eq_zero.mp (show z i - x i = 0 from LinearMap.mem_ker.mp h)

/-- Choose a basis among tight rows and reindex it by the coordinates. -/
theorem extreme_basis (hx : x ∈ (region L b).extremePoints ℝ) :
    ∃ c : D → I, LinearIndependent ℝ (L ∘ c) ∧
      ∀ z, (∀ i, L (c i) z = b (c i)) ↔ z = x := by
  classical
  let v := fun i : active L b x => L i.val
  obtain ⟨K,a,ha,hspan,hli⟩ := exists_linearIndependent' ℝ v
  have ht : Submodule.span ℝ (Set.range (v ∘ a)) = ⊤ := hspan.trans (span_active hx)
  have : Finite K := Finite.of_injective a ha
  let := Fintype.ofFinite K
  have hcard := finrank_eq_card_basis (Basis.mk hli ht.ge)
  rw [Subspace.dual_finrank_eq, finrank_pi] at hcard
  let e := Fintype.equivOfCardEq hcard
  refine ⟨fun i => (a (e i)).val,hli.comp e e.injective,unique_of_span ?_ (fun i =>
    (a (e i)).property)⟩
  change Submodule.span ℝ (Set.range ((v ∘ a) ∘ e)) = ⊤
  rwa [e.surjective.range_comp]

omit [Fintype D] [Finite I] in
/-- A feasible unique solution of tight equalities is extreme. -/
theorem extreme_of_unique (hx : x ∈ region L b) (c : D → I)
    (hs : ∀ z, (∀ i, L (c i) z = b (c i)) ↔ z = x) :
    x ∈ (region L b).extremePoints ℝ := by
  refine ⟨hx,?_⟩
  intro y hy z hz h
  obtain ⟨α,β,hα,hβ,hab,he⟩ := h
  apply (hs y).mp
  intro i
  have hi := (hs x).mpr rfl i
  rw [← he,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hi
  refine (hy (c i)).eq_or_lt.resolve_right fun hlt => ?_
  have hbad := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hlt hα)
    (mul_le_mul_of_nonneg_left (hz (c i)) hβ.le)
  rw [hi,← add_mul,hab,one_mul] at hbad
  exact lt_irrefl _ hbad

end Rows

variable (Q : Finset (D → ℝ))

def polytope : Set (D → ℝ) := {x | (∀ d, 0 ≤ x d) ∧ Passes x Q}

/-- The second summand encodes nonnegativity by negative coordinate rows. -/
def row : ↥Q ⊕ D → Dual ℝ (D → ℝ) :=
  Sum.elim (fun q => form q.val) (fun d => -LinearMap.proj d)

def rhs : ↥Q ⊕ D → ℝ := Sum.elim (fun _ => 1) (fun _ => 0)

theorem polytope_eq : polytope Q = region (row Q) (rhs Q) := by
  ext x
  constructor
  · rintro ⟨hx,hq⟩ (q|d)
    · exact hq q.val q.property
    · change -x d ≤ 0
      exact neg_nonpos.mpr (hx d)
  · intro h
    refine ⟨fun d => ?_,fun q hq => h (.inl ⟨q,hq⟩)⟩
    exact neg_nonpos.mp (show -x d ≤ 0 from h (.inr d))

/-- Separation makes the compactness hypothesis automatic. -/
theorem compact_of_separating (hn : ∀ q ∈ Q, ∀ d, 0 ≤ q d)
    (hsep : ∀ d, ∃ q ∈ Q, 0 < q d) : IsCompact (polytope Q) := by
  choose f hf hp using hsep
  have hc : IsClosed (polytope Q) := by
    rw [polytope_eq,region,Set.ofPred_forall]
    exact isClosed_iInter fun i =>
      isClosed_le (row Q i).toContinuousLinearMap.continuous continuous_const
  apply (isCompact_Icc (a := (0 : D → ℝ)) (b := fun d => 1 / f d d)).of_isClosed_subset hc
  rintro x ⟨hx,hs⟩
  refine ⟨hx,fun d => (le_div_iff₀ (hp d)).mpr ?_⟩
  exact (Finset.single_le_sum (f := fun i => x i * f d i)
    (fun i _ => mul_nonneg (hx i) (hn _ (hf d) i)) (Finset.mem_univ d)).trans
      (hs (f d) (hf d))

/-- A list of tight rows is a certificate if it is independent and its
equations have the indicated point as their unique solution. -/
def basisAt (c : D → ↥Q ⊕ D) (x : D → ℝ) : Prop :=
  LinearIndependent ℝ (row Q ∘ c) ∧
    ∀ z, (∀ i, row Q (c i) z = rhs Q (c i)) ↔ z = x

theorem vertex_iff (x : D → ℝ) :
    x ∈ (polytope Q).extremePoints ℝ ↔ x ∈ polytope Q ∧ ∃ c, basisAt Q c x := by
  rw [polytope_eq]
  constructor
  · exact fun hx => ⟨hx.1,extreme_basis hx⟩
  · rintro ⟨hx,c,_,hs⟩
    exact extreme_of_unique hx c hs

/-- Every violated objective has a violating vertex defined by exactly
one independent row per coordinate. Nonnegativity of the given tests
is unnecessary once compactness is assumed. -/
theorem violating_vertex (hc : IsCompact (polytope Q)) (r : D → ℝ) (B : ℝ)
    (hviol : ∃ y ∈ polytope Q, B < pair y r) :
    ∃ x ∈ polytope Q, B < pair x r ∧ (∀ z ∈ polytope Q, pair z r ≤ pair x r) ∧
      ∃ c, basisAt Q c x := by
  obtain ⟨y,hy,ht⟩ := hviol
  obtain ⟨x,hx,hm⟩ := extreme_max hc ⟨y,hy⟩ r
  exact ⟨x,hx.1,ht.trans_le (hm y hy),hm,((vertex_iff Q x).mp hx).2⟩

/-- Number of ordered lists, including dependent or repeated rows. -/
theorem count_lists [DecidableEq D] :
    Fintype.card (D → ↥Q ⊕ D) = (Q.card + Fintype.card D) ^ Fintype.card D := by
  rw [Fintype.card_fun,Fintype.card_sum,Fintype.card_coe]

/-- Only nonsingular lists are solved. Feasibility is tested afterwards. -/
abbrev Selection := {c : D → ↥Q ⊕ D // LinearIndependent ℝ (row Q ∘ c)}

def system (s : Selection Q) : (D → ℝ) →ₗ[ℝ] (D → ℝ) :=
  LinearMap.pi (fun i => row Q (s.val i))

theorem system_injective (s : Selection Q) : Function.Injective (system Q s) := by
  have hs := s.property.span_eq_top_of_card_eq_finrank'
    (by rw [Subspace.dual_finrank_eq,finrank_pi])
  intro x y h
  exact (unique_of_span (L := row Q) (b := fun j => row Q j y) (c := s.val) hs
    (x := y) (fun _ => rfl) x).mp (fun i => congrFun h i)

def solve (s : Selection Q) : D → ℝ :=
  (LinearEquiv.ofInjectiveEndo (system Q s) (system_injective Q s)).symm (rhs Q ∘ s.val)

theorem solve_iff (s : Selection Q) (x : D → ℝ) :
    (∀ i, row Q (s.val i) x = rhs Q (s.val i)) ↔ x = solve Q s := by
  let e := LinearEquiv.ofInjectiveEndo (system Q s) (system_injective Q s)
  change (∀ i, e x i = (rhs Q ∘ s.val) i) ↔ x = e.symm (rhs Q ∘ s.val)
  rw [← funext_iff, e.eq_symm_apply]

open Classical in
def vertices : Finset (D → ℝ) :=
  (Finset.univ.image (solve Q)).filter (fun x => x ∈ polytope Q)

theorem vertices_spec (x : D → ℝ) :
    x ∈ vertices Q ↔ x ∈ (polytope Q).extremePoints ℝ := by
  classical
  rw [vertices,Finset.mem_filter,Finset.mem_image,vertex_iff]
  constructor
  · rintro ⟨⟨s,_,rfl⟩,hx⟩
    exact ⟨hx,s.val,s.property,solve_iff Q s⟩
  · rintro ⟨hx,c,hc,hu⟩
    let s : Selection Q := ⟨c,hc⟩
    exact ⟨⟨s,Finset.mem_univ _,((solve_iff Q s x).mp ((hu x).mpr rfl)).symm⟩,hx⟩

theorem vertices_card :
    (vertices Q).card ≤ (Q.card + Fintype.card D) ^ Fintype.card D := by
  classical
  rw [← count_lists Q]
  unfold vertices
  refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_univ]
  exact Fintype.card_subtype_le _

/-- The same finite list suffices for every objective, including when the
family of new tests is infinite. -/
theorem finite_test (hc : IsCompact (polytope Q)) (R : Set (D → ℝ)) (B : ℝ) :
    (∀ y ∈ polytope Q, ∀ r ∈ R, pair y r ≤ B) ↔
    (∀ x ∈ vertices Q, ∀ r ∈ R, pair x r ≤ B) := by
  refine ⟨fun h x hx => h x ((vertices_spec Q x).mp hx).1,?_⟩
  intro h y hy r hr
  by_contra! hgt
  obtain ⟨x,hx,ht,_,hc'⟩ := violating_vertex Q hc r B ⟨y,hy,hgt⟩
  exact ht.not_ge (h x ((vertices_spec Q x).mpr ((vertex_iff Q x).mpr ⟨hx,hc'⟩)) r hr)

section Rational

private def ratForm (q : D → ℚ) : Dual ℚ (D → ℚ) where
  toFun x := ∑ i, x i * q i
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum, mul_assoc]

private def ratRow (f : ↥Q → D → ℚ) : ↥Q ⊕ D → Dual ℚ (D → ℚ) :=
  Sum.elim (fun q => ratForm (f q)) (fun d => -LinearMap.proj d)

private def ratRhs : ↥Q ⊕ D → ℚ := Sum.elim (fun _ => 1) (fun _ => 0)

private theorem ratRow_cast (f : ↥Q → D → ℚ)
    (hf : ∀ (q : ↥Q) d, (f q d : ℝ) = q.val d)
    (i : ↥Q ⊕ D) (x : D → ℚ) :
    (ratRow Q f i x : ℝ) = row Q i (fun d => (x d : ℝ)) := by
  cases i with
  | inl q =>
    change ((∑ d, x d * f q d : ℚ) : ℝ) = ∑ d, (x d : ℝ) * q.val d
    simp [hf]
  | inr d =>
    change ((-x d : ℚ) : ℝ) = -(x d : ℝ)
    simp

/-- With rational test entries the selected square system is also
invertible over the rationals. Casting its solution recovers the same
point as the real system. -/
theorem solve_rational (hq : ∀ q ∈ Q, ∀ d, ∃ t : ℚ, (t : ℝ) = q d) (s : Selection Q) :
    ∃ y : D → ℚ, (fun d => (y d : ℝ)) = solve Q s := by
  choose f hf using fun (q : ↥Q) (d : D) => hq q.val q.property d
  let T : (D → ℚ) →ₗ[ℚ] (D → ℚ) := LinearMap.pi fun i => ratRow Q f (s.val i)
  have hinj : Function.Injective T := by
    intro x y h
    have he : (fun d => (x d : ℝ)) = (fun d => (y d : ℝ)) := by
      apply system_injective Q s
      funext i
      change row Q (s.val i) _ = row Q (s.val i) _
      rw [← ratRow_cast Q f hf, ← ratRow_cast Q f hf]
      exact congrArg (fun t : ℚ => (t : ℝ)) (congrFun h i)
    funext i
    exact Rat.cast_injective (congrFun he i)
  obtain ⟨y,hy⟩ := LinearMap.injective_iff_surjective.mp hinj (ratRhs Q ∘ s.val)
  refine ⟨y,(solve_iff Q s _).mp ?_⟩
  intro i
  rw [← ratRow_cast Q f hf]
  have he : ratRow Q f (s.val i) y = ratRhs Q (s.val i) := congrFun hy i
  rw [he]
  cases s.val i <;> simp [ratRhs,rhs]

theorem vertices_rational (hq : ∀ q ∈ Q, ∀ d, ∃ t : ℚ, (t : ℝ) = q d)
    {x : D → ℝ} (hx : x ∈ vertices Q) :
    ∃ y : D → ℚ, (fun d => (y d : ℝ)) = x := by
  classical
  rw [vertices,Finset.mem_filter,Finset.mem_image] at hx
  obtain ⟨⟨s,_,rfl⟩,_⟩ := hx
  exact solve_rational Q hq s

end Rational

end FlowVertex
end

#print axioms FlowVertex.extreme_basis
#print axioms FlowVertex.compact_of_separating
#print axioms FlowVertex.vertex_iff
#print axioms FlowVertex.violating_vertex
#print axioms FlowVertex.count_lists
#print axioms FlowVertex.solve_iff
#print axioms FlowVertex.vertices_spec
#print axioms FlowVertex.vertices_card
#print axioms FlowVertex.finite_test
#print axioms FlowVertex.solve_rational
#print axioms FlowVertex.vertices_rational
