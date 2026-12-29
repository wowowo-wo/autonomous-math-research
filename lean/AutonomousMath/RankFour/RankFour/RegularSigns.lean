import RankFour.UnitaryWords

/-! The negative eigenspace of a fixed-point-free central involution
in the regular representation, in coordinates valid over every field. -/

namespace RankFour.Signed

open Module
open scoped InnerProductSpace

variable {Q : Type} [Group Q] {j : Q} {d : ℕ}

structure Pairs (j : Q) (d : ℕ) where
  e : Fin d ⊕ Fin d ≃ Q
  flip : ∀ i, e (.inr i) = j * e (.inl i)
  square : j * j = 1
  central : ∀ g, j * g = g * j

theorem make_pairs [Fintype Q] (hne : j ≠ 1) (hjj : j * j = 1)
    (cen : ∀ g, j * g = g * j) : ∃ d : ℕ, 0 < d ∧ Nonempty (Pairs j d) := by
  classical
  let f := Fintype.equivFin Q
  let A := {x : Q // f x < f (j * x)}
  let m := Fintype.card A
  let a := (Fintype.equivFin A).symm
  let b (x : Fin m ⊕ Fin m) : Q := Sum.elim (fun i => (a i).val) (fun i => j * (a i).val) x
  have jj (x : Q) : j * (j * x) = x := by rw [← mul_assoc, hjj, one_mul]
  have apart (i k : Fin m) : (a i).val ≠ j * (a k).val := by
    intro eq
    have := (a i).property
    rw [eq, jj] at this
    exact this.not_ge (a k).property.le
  have bij : Function.Bijective b := by
    constructor
    · rintro (i|i) (k|k) eq
      · exact congrArg Sum.inl (a.injective (Subtype.ext eq))
      · exact (apart i k eq).elim
      · exact (apart k i eq.symm).elim
      · exact congrArg Sum.inr (a.injective (Subtype.ext (mul_left_cancel eq)))
    · intro x
      have diff : f x ≠ f (j * x) := fun eq =>
        hne (mul_right_cancel ((f.injective eq).symm.trans (one_mul x).symm))
      rcases lt_or_gt_of_ne diff with lt | gt
      · obtain ⟨i,hi⟩ := a.surjective ⟨x,lt⟩
        exact ⟨.inl i,congrArg Subtype.val hi⟩
      · obtain ⟨i,hi⟩ := a.surjective ⟨j*x,by rw [jj]; exact gt⟩
        refine ⟨.inr i, ?_⟩
        change j * (a i).val = x
        rw [hi]
        exact jj x
  have hm : 0 < m := by
    obtain ⟨i|i,_⟩ := bij.2 1 <;> exact Nat.zero_lt_of_lt i.isLt
  exact ⟨m,hm,⟨Equiv.ofBijective b bij, fun _ => rfl, hjj, cen⟩⟩

namespace Pairs

variable (p : Pairs j d) {K : Type} [Field K]

def expand (x : Fin d → K) (q : Q) : K :=
  Sum.elim x (fun i => -x i) (p.e.symm q)

@[simp] theorem pos (x : Fin d → K) (i) : p.expand x (p.e (.inl i)) = x i := by
  simp [expand]

@[simp] theorem neg (x : Fin d → K) (i) : p.expand x (p.e (.inr i)) = -x i := by
  simp [expand]

theorem odd (x : Fin d → K) (q : Q) : p.expand x (j * q) = -p.expand x q := by
  obtain ⟨i|i,rfl⟩ := p.e.surjective q
  · rw [← p.flip, neg, pos]
  · rw [neg, p.flip, ← mul_assoc, p.square, one_mul, pos, neg_neg]

def act (K : Type) [Field K] (g : Q) : End K (Fin d → K) where
  toFun x i := p.expand x (g⁻¹ * p.e (.inl i))
  map_add' x y := by
    ext i
    simp only [Pi.add_apply, expand]
    cases p.e.symm (g⁻¹ * p.e (.inl i)) <;> simp [add_comm]
  map_smul' a x := by
    ext i
    simp only [Pi.smul_apply, expand]
    cases p.e.symm (g⁻¹ * p.e (.inl i)) <;> simp

theorem expand_act (g : Q) (x : Fin d → K) (q : Q) :
    p.expand (p.act K g x) q = p.expand x (g⁻¹ * q) := by
  obtain ⟨i|i,rfl⟩ := p.e.surjective q
  · exact p.pos _ _
  · rw [p.neg, p.flip, ← mul_assoc, ← p.central, mul_assoc, p.odd]
    rfl

theorem act_one (K : Type) [Field K] : p.act K 1 = 1 := by
  apply LinearMap.ext
  intro x
  funext i
  change p.expand x (1⁻¹ * p.e (.inl i)) = x i
  simp

theorem act_mul (K : Type) [Field K] (a b : Q) :
    p.act K (a*b) = p.act K a * p.act K b := by
  apply LinearMap.ext
  intro x
  funext i
  change p.expand x ((a*b)⁻¹ * p.e (.inl i)) =
    p.expand (p.act K b x) (a⁻¹ * p.e (.inl i))
  rw [expand_act, mul_inv_rev, mul_assoc]

def rep (K : Type) [Field K] : Q →* (End K (Fin d → K))ˣ where
  toFun g := ⟨p.act K g, p.act K g⁻¹,
    by rw [← act_mul, mul_inv_cancel, act_one],
    by rw [← act_mul, inv_mul_cancel, act_one]⟩
  map_one' := Units.ext (p.act_one K)
  map_mul' a b := Units.ext (p.act_mul K a b)

theorem sign (K : Type) [Field K] : p.rep K j = -1 := by
  apply Units.ext
  apply LinearMap.ext
  intro x
  funext i
  change p.expand x (j⁻¹ * p.e (.inl i)) = -x i
  rw [inv_eq_of_mul_eq_one_right p.square, p.odd, p.pos]

variable (k : Type) [RCLike k] [Fintype Q]

theorem twice (x y : Fin d → k) :
    ∑ q, ⟪p.expand x q, p.expand y q⟫_k = 2 * ∑ i, ⟪x i, y i⟫_k := by
  rw [← p.e.sum_comp (fun q => ⟪p.expand x q, p.expand y q⟫_k), Fintype.sum_sum_type]
  simp only [p.pos, p.neg, inner_neg_left, inner_neg_right, neg_neg, two_mul]

theorem rep_mem (g : Q) : p.rep k g ∈ unitary k d := by
  rw [unitary_iff]
  intro x y
  apply mul_left_cancel₀ (by norm_num : (2 : k) ≠ 0)
  change 2 * ∑ i, ⟪p.act k g x i,p.act k g y i⟫_k = _
  rw [← twice p k, ← twice p k]
  simp only [expand_act]
  exact Equiv.sum_comp (Equiv.mulLeft g⁻¹) (fun q => ⟪p.expand x q,p.expand y q⟫_k)

end Pairs

end RankFour.Signed
