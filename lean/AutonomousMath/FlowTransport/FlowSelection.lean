import FlowOpt

/-!
Greedy selection of unit-cost ambient tests. A history can always be
extended if its tests fail to suffice. A bound on the lengths of finite
histories thus proves existence with the same bound on additions.
-/

noncomputable section
namespace FlowSelection

open FlowLift FlowTrim

variable {A V E : Type} [Fintype A] [Fintype E]
variable (G : Graph A V E) (hi : Function.Injective G.label)

/-- The singleton tests, represented by minimum-cost extensions. -/
structure Start where
  d : A → PM V
  unit : ∀ a, cost G (d a) = 1
  norm : ∀ a, (G.network hi).restrict (d a).d =
    fun i j => ((G.network hi).phi (cut a))⁻¹ * cut a i j
  sep : ∀ a b, a ≠ b → 0 < (d a).d (G.label a) (G.label b)

theorem exists_start (hc : ∀ x y, (G.network hi).Linked x y)
    (hk : 2 ≤ Fintype.card A) : Nonempty (Start G hi) := by
  have hp (a : A) : 0 < (G.network hi).phi (cut a) := by
    obtain ⟨b,hb⟩ := Fintype.exists_ne_of_one_lt_card hk a
    exact (G.network hi).cut_pos_of_linked hb (hc _ _)
  choose d hd hu using fun a => G.extend_minimum hi hc a (cut_pseudo a)
  let r (a : A) := mkPM ((d a).isPseudo.scale (inv_pos.mpr (hp a)).le)
  refine ⟨⟨r, ?_, ?_, ?_⟩⟩
  · intro a
    rw [← G.cost_eq hi]
    change (G.network hi).cost (fun x y => ((G.network hi).phi (cut a))⁻¹ * (d a).d x y) = 1
    rw [Network.cost_scale, G.cost_eq hi, hu, inv_mul_cancel₀ (hp a).ne']
  · intro a
    funext i j
    exact congrArg (((G.network hi).phi (cut a))⁻¹ * ·) (hd a i j)
  · intro a b hab
    change 0 < ((G.network hi).phi (cut a))⁻¹ * (d a).d (G.label a) (G.label b)
    rw [hd]
    have he : cut a a b = 1 := by simp [cut, line, flag, hab.symm]
    rw [he, mul_one]
    exact inv_pos.mpr (hp a)

/-- A single maximizing response to a demand that passes every singleton. -/
structure Step (η : ℝ) where
  y : DistFn A
  d : PM V
  nonneg : ∀ a b, 0 ≤ y a b
  unit : cost G d = 1
  maximizes : ∀ q, IsPseudo q → (G.network hi).phi q ≤ 1 → pairing y q ≤ bill G y d
  violates : 1 + η < bill G y d
  cuts : ∀ a, pairing y (fun i j => ((G.network hi).phi (cut a))⁻¹ * cut a i j) ≤ 1

/-- The initial singleton tests are separate from these additions. -/
structure Run (η : ℝ) (n : ℕ) where
  step : Fin n → Step G hi η
  earlier : ∀ i j, i < j → bill G (step j).y (step i).d ≤ 1

variable {G hi} {η : ℝ} {n : ℕ}

def family (S : Start G hi) (H : Run G hi η n) : A ⊕ Fin n → PM V :=
  Sum.elim S.d fun i => (H.step i).d

theorem step_if_insufficient (hc : ∀ x y, (G.network hi).Linked x y)
    (a : A) (hη : 0 < η) (S : Start G hi) (H : Run G hi η n)
    (h : ¬ sufficient G (family S H) η) :
    ∃ s : Step G hi η, ∀ i, bill G s.y (H.step i).d ≤ 1 := by
  unfold sufficient at h
  simp only [not_forall, not_le] at h
  obtain ⟨y,hy,hpass,r,hbad⟩ := h
  have hp : 0 < 1 + η := by linarith
  have hfail : ¬ passes G (fun i j => (1 + η)⁻¹ * y i j) := by
    intro hf
    have ht := hf r
    rw [bill_scale, inv_mul_le_iff₀ hp] at ht
    exact hbad.not_ge ht
  obtain ⟨q,_,_,hv,hmax,d,hd,hunit⟩ := G.exists_violating_maximizer hi hc a y (1+η) hp hfail
  have he : (G.network hi).restrict d.d = q := funext fun i => funext (hd i)
  rw [← he, G.bill_eq] at hv hmax
  refine ⟨⟨y,d,hy,hunit,hmax,hv,?_⟩,fun i => hpass (.inr i)⟩
  intro b
  rw [← S.norm b, G.bill_eq]
  exact hpass (.inl b)

theorem Run.extend (H : Run G hi η n) (s : Step G hi η)
    (hp : ∀ i, bill G s.y (H.step i).d ≤ 1) : Nonempty (Run G hi η (n+1)) := by
  refine ⟨⟨Fin.snoc H.step s,?_⟩⟩
  intro i j hij
  cases i using Fin.lastCases with
  | last => exact ((Fin.le_last j).not_gt hij).elim
  | cast i =>
    cases j using Fin.lastCases with
    | last =>
      rw [Fin.snoc_castSucc, Fin.snoc_last]
      exact hp i
    | cast j =>
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact H.earlier i j (Fin.castSucc_lt_castSucc_iff.mp hij)

/-- The order of quantifiers in the packing hypothesis only requires a
bound on finite runs. No infinite sequence of choices is needed. -/
theorem exists_of_bound (G : Graph A V E) (hi : Function.Injective G.label)
    (hc : ∀ x y, (G.network hi).Linked x y) (hk : 2 ≤ Fintype.card A)
    (hη : 0 < η) {B : ℝ} (hbound : ∀ n, Run G hi η n → (n : ℝ) ≤ B) :
    ∃ n : ℕ, ∃ ρ : A ⊕ Fin n → PM V, (n : ℝ) ≤ B ∧ sufficient G ρ η ∧
      (∀ i, cost G (ρ i) = 1) ∧ ∀ a b, a ≠ b → 0 < (ρ (.inl a)).d (G.label a) (G.label b) := by
  obtain ⟨S⟩ := exists_start G hi hc hk
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card A by omega)
  suffices h : ∃ n, ∃ H : Run G hi η n, sufficient G (family S H) η by
    obtain ⟨n,H,hs⟩ := h
    refine ⟨n,family S H,hbound n H,hs,?_,S.sep⟩
    rintro (i|i)
    · exact S.unit i
    · exact (H.step i).unit
  by_contra h
  have runs : ∀ n, Nonempty (Run G hi η n) := by
    intro n
    induction n with
    | zero => exact ⟨⟨Fin.elim0,fun i => Fin.elim0 i⟩⟩
    | succ n ih =>
      obtain ⟨H⟩ := ih
      obtain ⟨s,hp⟩ := step_if_insufficient hc a hη S H (fun hs => h ⟨n,H,hs⟩)
      exact H.extend s hp
  obtain ⟨m,hm⟩ := exists_nat_gt B
  obtain ⟨H⟩ := runs m
  exact hm.not_ge (hbound m H)

end FlowSelection
end

#print axioms FlowSelection.exists_start
#print axioms FlowSelection.step_if_insufficient
#print axioms FlowSelection.exists_of_bound
