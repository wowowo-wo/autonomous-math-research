import DimensionGrowth.Factor
import Mathlib.Topology.MetricSpace.Basic

/-! The order of the quantifiers matters for finite inputs.
A single word length rules out a proposed palette and mesh together. -/

namespace DimensionGrowth

/-- Every proposed pair of finite bounds fails on one finite metric space.
The same input works at every positive scale below the threshold. -/
theorem finite_witness (q : ℕ) (D : ℝ) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Finite X),
    (∀ (N : ℕ), 1 ≤ N → ∀ s : ℝ, 0 < s → s < (↑((N+1)/2 : ℕ) : ℝ) →
      ∃ (I : Type) (C : I → Set X), SparseCover C s (4*s) N) ∧
      (∀ c : X → Fin q, ¬ BoundedColoring 1 D c) := by
  obtain ⟨m,hm⟩ := exists_nat_gt D
  let k := m+q
  let X := {x : Space // x.1 = k}
  let e : Block k → X := fun x => ⟨⟨k,x⟩,rfl⟩
  have onto : Function.Surjective e := by
    rintro ⟨⟨l,x⟩,h⟩
    change l = k at h
    subst l
    exact ⟨x,rfl⟩
  refine ⟨X,inferInstance,Finite.of_surjective e onto,?_,?_⟩
  · intro N hN s hs lt
    obtain ⟨I,C,hc,diam,sparse⟩ := sharp_lower.2.1 N hN s hs lt
    let A (i : I) : Set X := {x | x.val ∈ C i}
    refine ⟨I,A,fun x => hc x.val,fun i x hx y hy => diam i x.val hx y.val hy,?_⟩
    intro x
    have sub : hits A x s ⊆ hits C x.val s := by
      rintro i ⟨y,hy,mem⟩
      exact ⟨y.val,hy,mem⟩
    exact ⟨(sparse x.val).1.subset sub,
      (Set.ncard_le_ncard sub (sparse x.val).1).trans (sparse x.val).2⟩
  · intro c h
    let f : Block k → Fin (k+1) := fun x => Fin.castLE (by unfold k; omega) (c (e x))
    have big : tower (Fintype.card (Fin (k+1) × Set (Fin (k+1)))) k <
        Fintype.card (Alphabet k) := by simp [Alphabet,letters]
    obtain ⟨x,z,t,far⟩ := obstruction k big f
    have runs {l : ℕ} {u v : Block k} (p : Run f l u v) :
        Relation.ReflTransGen (fun a b => dist a b ≤ (1 : ℝ) ∧ c a = c b) (e u) (e v) := by
      induction p with
      | nil => exact .refl
      | cons hs hc _ ih =>
        apply Relation.ReflTransGen.head _ ih
        constructor
        · obtain ⟨s,_,rfl,rfl⟩ := hs
          change (length (A := Alphabet) ⟨k,_⟩ ⟨k,_⟩ : ℝ) ≤ 1
          rw [in_block]
          exact_mod_cast step_le s
        · exact Fin.ext (congrArg (fun i : Fin (k+1) => i.val) hc)
    have d := h _ _ (runs t)
    change (length (A := Alphabet) ⟨k,x⟩ ⟨k,z⟩ : ℝ) ≤ D at d
    rw [in_block,far] at d
    have : k+1 < m := by exact_mod_cast d.trans_lt hm
    unfold k at this
    omega

/-- On finite inputs, even if the output palette and mesh can depend on
the scale factor and multiplicity, the threshold cannot be lowered. -/
theorem finite_factor_iff (N : ℕ) (hN : 1 ≤ N) (a : ℝ) (ha : 0 < a) :
    (↑((N+1)/2 : ℕ) : ℝ) ≤ a ↔
    ∃ (q : ℕ) (B : ℝ), ∀ (X I : Type) [MetricSpace X] [Finite X] (C : I → Set X),
      SparseCover C a (4*a) N → ∃ c : X → Fin q, BoundedColoring 1 B c := by
  constructor
  · intro le
    refine ⟨N,4*a+2*a,?_⟩
    intro X I inst fin C h
    apply (factor_iff N hN a ha).mp le X I 1 _ (enlarge C a) zero_lt_one
    rw [mul_one]
    exact enlarge_cover h
  · rintro ⟨q,B,convert⟩
    by_contra! lt
    obtain ⟨X,inst,fin,sparse,bad⟩ := finite_witness q B
    obtain ⟨I,C,h⟩ := sparse N hN a ha lt
    obtain ⟨c,hc⟩ := convert X I C h
    exact bad c hc

end DimensionGrowth
