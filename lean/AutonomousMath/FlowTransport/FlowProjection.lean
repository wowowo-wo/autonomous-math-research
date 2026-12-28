import FlowRational
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Rational projection on a finite family

Approximating the values of a rational vector-space basis simultaneously
on finitely many open positivity conditions gives a linear retraction.
It preserves exact linear equalities. Including the slacks among the
tested values also preserves the required weak inequalities.
-/

namespace FlowRational
open Filter Topology Module
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- Multiplication by a rational scalar commutes with a rational-linear map. -/
theorem project_mul (π : ℝ →ₗ[ℚ] ℝ) (x : ℝ) {y : ℝ} (hy : IsQ y) :
    π (x*y) = π x * y := by
  obtain ⟨q,rfl⟩ := hy
  rw [mul_comm, ← Rat.smul_def, map_smul, Rat.smul_def, mul_comm]

/-- A rational-linear retraction of the reals onto the rationals that
preserves positivity on any prescribed finite family. -/
theorem projection (T : Finset ℝ) :
    ∃ π : ℝ →ₗ[ℚ] ℝ, (∀ x, IsQ (π x)) ∧ (∀ x, IsQ x → π x = x) ∧
      (∀ x ∈ T, 0 ≤ x → 0 ≤ π x) ∧ (∀ x ∈ T, 0 < x → 0 < π x) := by
  classical
  let I := Free.ChooseBasisIndex ℚ ℝ
  let b : Basis I ℚ ℝ := Free.chooseBasis ℚ ℝ
  let C := (insert 1 T).filter (fun x => 0 < x)
  let O (x : ℝ) := {u : I → ℝ | 0 < b.constr ℚ u x}
  have ho (x : ℝ) : IsOpen (O x) := by
    apply isOpen_lt continuous_const
    simp only [Basis.constr_apply, Finsupp.sum, Rat.smul_def]
    exact continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_apply i))
  have hb : b.constr ℚ (fun i => b i) = LinearMap.id := b.constr_self ℚ LinearMap.id
  have hn : (⋂ x ∈ C, O x).Nonempty := by
    refine ⟨fun i => b i, Set.mem_iInter₂.mpr ?_⟩
    intro x hx
    change 0 < b.constr ℚ (fun i => b i) x
    rw [hb]
    exact (Finset.mem_filter.mp hx).2
  have hd : DenseRange (fun q : I → ℚ => fun i => (q i:ℝ)) :=
    DenseRange.piMap (X := fun _ : I => ℚ) (Y := fun _ => ℝ)
      (f := fun _ => Rat.cast) (fun _ => Rat.denseRange_cast)
  obtain ⟨q,hq⟩ := hd.exists_mem_open (isOpen_biInter_finset fun x _ => ho x) hn
  let L : ℝ →ₗ[ℚ] ℝ := b.constr ℚ (fun i => (q i:ℝ))
  have hL (x : ℝ) : IsQ (L x) := by
    refine ⟨b.constr ℚ q x, ?_⟩
    simp only [L, Basis.constr_apply, Finsupp.sum, Rat.smul_def, Rat.cast_id, Rat.cast_sum,
      Rat.cast_mul]
  have hp (x : ℝ) (hx : x ∈ C) : 0 < L x := Set.mem_iInter₂.mp hq x hx
  have h1 := hp 1 (Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,zero_lt_one⟩)
  let π : ℝ →ₗ[ℚ] ℝ := (L 1)⁻¹ • L
  have hπ (x : ℝ) : π x = L x / L 1 := by
    change (L 1)⁻¹ * L x = _
    rw [inv_mul_eq_div]
  have pos (x : ℝ) (hx : x ∈ T) (h : 0 < x) : 0 < π x := by
    rw [hπ]
    exact div_pos (hp x (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hx,h⟩)) h1
  refine ⟨π,fun x => by rw [hπ]; exact (hL x).div (hL 1),?_,?_,pos⟩
  · intro x hx
    have h := project_mul π 1 hx
    rw [one_mul,hπ 1,div_self h1.ne',one_mul] at h
    exact h
  · intro x hx h
    rcases h.eq_or_lt with h|h
    · rw [← h,map_zero]
    exact (pos x hx h).le


/-- Rationalize a finite family of marginals and all pair couplings
simultaneously. Zero entries in the marginals stay zero, so all terminal
atom constraints are preserved. -/
theorem rationalize_transport {V S : Type} [Fintype V] [Fintype S]
    (d : S → S → ℝ) (B : V → V → ℝ)
    (hd : ∀ i j, IsQ (d i j)) (hB : ∀ x y, IsQ (B x y))
    (μ : V → S → ℝ) (γ : V → V → S → S → ℝ)
    (hm : ∀ x, ∑ i, μ x i = 1) (hn : ∀ x i, 0 ≤ μ x i)
    (hg : ∀ x y i j, 0 ≤ γ x y i j)
    (hr : ∀ x y i, ∑ j, γ x y i j = μ x i)
    (hc : ∀ x y j, ∑ i, γ x y i j = μ y j)
    (he : ∀ x y, (∑ i, ∑ j, γ x y i j * d i j) ≤ B x y) :
    ∃ (ν : V → S → ℝ) (δ : V → V → S → S → ℝ),
      (∀ x i, IsQ (ν x i)) ∧ (∀ x y i j, IsQ (δ x y i j)) ∧
      (∀ x, ∑ i, ν x i = 1) ∧ (∀ x i, 0 ≤ ν x i) ∧
      (∀ x i, μ x i = 0 → ν x i = 0) ∧ (∀ x y i j, 0 ≤ δ x y i j) ∧
      (∀ x y i, ∑ j, δ x y i j = ν x i) ∧ (∀ x y j, ∑ i, δ x y i j = ν y j) ∧
      (∀ x y, (∑ i, ∑ j, δ x y i j * d i j) ≤ B x y) := by
  classical
  let A := Finset.univ.image (fun z : V × S => μ z.1 z.2)
  let C := Finset.univ.image (fun z : V × V × S × S => γ z.1 z.2.1 z.2.2.1 z.2.2.2)
  let gap (x y : V) := B x y - ∑ i, ∑ j, γ x y i j * d i j
  let D := Finset.univ.image (fun z : V × V => gap z.1 z.2)
  obtain ⟨π,hq,hf,hnn,_⟩ := projection (A ∪ C ∪ D)
  refine ⟨fun x i => π (μ x i),fun x y i j => π (γ x y i j),
    fun x i => hq _,fun x y i j => hq _,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x
    rw [← map_sum,hm,hf 1 ⟨1,by norm_num⟩]
  · intro x i
    apply hnn _ _ (hn x i)
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
      (Or.inl (Finset.mem_image.mpr ⟨(x,i),Finset.mem_univ _,rfl⟩))))
  · intro x i hi
    simp only [hi,map_zero]
  · intro x y i j
    apply hnn _ _ (hg x y i j)
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
      (Or.inr (Finset.mem_image.mpr ⟨(x,y,i,j),Finset.mem_univ _,rfl⟩))))
  · intro x y i
    rw [← map_sum,hr]
  · intro x y j
    rw [← map_sum,hc]
  · intro x y
    have h := hnn (gap x y) (Finset.mem_union.mpr
      (Or.inr (Finset.mem_image.mpr ⟨(x,y),Finset.mem_univ _,rfl⟩))) (sub_nonneg.mpr (he x y))
    simp only [gap,map_sub,hf _ (hB x y),map_sum,project_mul π _ (hd _ _),sub_nonneg] at h
    exact h


/-- For finitely many rational labels the entire transport plan can be
taken rational. P need not be disjoint from the list of labels. -/
theorem rational_transport {k : ℕ} {P : Finset (FlowCube.Cube k)} {ε : ℚ}
    (hk : 0 < k) (hε : 0 < ε) (hu : ε ≤ 1)
    (hp : P.Nonempty) (hpk : P.card ≤ k) (hq : ∀ p ∈ P, RationalPoint p)
    (l r : FlowCube.Cube k) (hr : RationalPoint r)
    (bounds : ∀ p ∈ P, ∀ i, l i ≤ p i ∧ p i ≤ r i)
    {V : Type} [Fintype V] (v : V → FlowCube.Cube k) (hv : ∀ x, RationalPoint (v x)) :
    ∃ S : Finset (FlowCube.Cube k), P ⊆ S ∧ (∀ s ∈ S, ∀ i, l i ≤ s i ∧ s i ≤ r i) ∧
      (∀ s ∈ S, RationalPoint s) ∧ S.card ≤ FlowLift.stateCount k ε ∧
      ∃ (ν : V → S → ℝ) (δ : V → V → S → S → ℝ),
        (∀ x i, IsQ (ν x i)) ∧ (∀ x y i j, IsQ (δ x y i j)) ∧
        (∀ x, ∑ i, ν x i = 1) ∧ (∀ x i, 0 ≤ ν x i) ∧
        (∀ x, v x ∈ P → ∀ i : S, i.val ≠ v x → ν x i = 0) ∧
        (∀ x y i j, 0 ≤ δ x y i j) ∧
        (∀ x y i, ∑ j, δ x y i j = ν x i) ∧ (∀ x y j, ∑ i, δ x y i j = ν y j) ∧
        (∀ x y, (∑ i, ∑ j, δ x y i j * dist i.val j.val) ≤
          (1+(ε:ℝ))*dist (v x) (v y)) := by
  obtain ⟨S,hPS,hbox,hQ,hs,μ,hm,hn,hfix,γ,hg,hrow,hcol,hcost⟩ :=
    rational_support hk hε hu hp hpk hq l r hr bounds
  have hfactor : IsQ (1+(ε:ℝ)) := (show IsQ 1 from ⟨1,by norm_num⟩).add ⟨ε,rfl⟩
  obtain ⟨ν,δ,hν,hδ,hm',hn',hz,hg',hr',hc',he'⟩ :=
    rationalize_transport (fun i j : S => dist i.val j.val)
      (fun x y => (1+(ε:ℝ))*dist (v x) (v y))
      (fun i j => rational_dist hk (hQ i i.property) (hQ j j.property))
      (fun x y => hfactor.mul (rational_dist hk (hv x) (hv y)))
      (fun x => μ (v x)) (fun x y => γ (v x) (v y)) (fun x => hm _) (fun x => hn _)
      (fun x y => hg _ _) (fun x y => hrow _ _) (fun x y => hcol _ _)
      (fun x y => hcost _ _)
  exact ⟨S,hPS,hbox,hQ,hs,ν,δ,hν,hδ,hm',hn',fun x hx i hi =>
    hz x i (hfix _ hx i hi),hg',hr',hc',he'⟩


#print axioms project_mul
#print axioms projection
#print axioms rationalize_transport
#print axioms rational_transport

end FlowRational
