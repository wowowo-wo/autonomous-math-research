import RankFour.ProjectiveUpper
import RankFour.SignedRank
import RankFour.MagicTwo

/-! The same finite graph for both projective models, every algebraic
model of characteristic different from two and the all-fields lower bound. -/

namespace RankFour.Signed

open Module

variable {α β I T : Type} (s : CycleGraph.Data I T)

def UnitarySolvable (W : β → FreeGroup α) (neg : β → Bool)
    (K : Type) [RCLike K] (d : ℕ) : Prop :=
  ∃ v : α → (End K (Fin d → K))ˣ, (∀ a, v a ∈ unitary K d) ∧
    ∀ b, (FreeGroup.lift v (W b)).val = if neg b then -1 else 1

def ProjectiveProfile (W : β → FreeGroup α) (neg : β → Bool) : Prop :=
  ∀ (K : Type) [RCLike K] (d r : ℕ), 0 < d →
    (s.Projective K d r ↔ 4*d < r ∨ (r = 4*d ∧ UnitarySolvable W neg K d))

theorem projective_profile (W : β → FreeGroup α) (neg : β → Bool)
    (h : ∀ (K : Type) [RCLike K] (d : ℕ) [NeZero d],
      (∃ v : I → (End K (Fin d → K))ˣ, (∀ j, v j ∈ unitary K d) ∧
        ∀ t, (s.product v t)^2 = 1 ∧
        finrank K (LinearMap.range ((s.product v t).val - 1)) ≤ 1) ∧
      ((∃ v : I → (End K (Fin d → K))ˣ, (∀ j, v j ∈ unitary K d) ∧
        ∀ t, s.product v t = 1) ↔
        ∃ v : α → (End K (Fin d → K))ˣ, (∀ a, v a ∈ unitary K d) ∧ Realizes W neg 0 v)) :
    ProjectiveProfile s W neg := by
  intro K _ d r hd
  let : NeZero d := ⟨hd.ne'⟩
  obtain ⟨⟨u,hu,near⟩,iff⟩ := h K d
  unfold UnitarySolvable
  simp only [exact_iff] at iff
  rw [← iff]
  let f := euclid K d
  let := NormedAddCommGroup.induced _ _ f f.injective
  let := InnerProductSpace.induced f
  have dim : finrank K (Fin d → K) = d := by simp
  constructor
  · intro fit
    rcases (s.projective_lower fit).eq_or_lt with eq|lt
    · subst r
      refine Or.inr ⟨rfl, ?_⟩
      exact s.projective_extract (E := Fin d → K) (by rw [dim]; exact fit)
    · exact Or.inl lt
  · rintro (lt|⟨rfl,v,mem,prod⟩)
    · have b := s.projective_upper u (r - 4*d) hu (fun t =>
        ⟨(near t).1, (near t).2.trans (by omega)⟩)
      rwa [dim, Nat.add_sub_of_le lt.le] at b
    · have b := s.projective_upper v 0 mem (fun t => by
        rw [prod]
        simp)
      rwa [dim, add_zero] at b

/-- A common-graph assertion at every positive rank. -/
def Simultaneous [Finite I] [Finite T] (W : β → FreeGroup α) (neg : β → Bool) : Prop :=
  RankProfile W neg s.adj ∧ ProjectiveProfile s W neg ∧
    ∀ (K : Type) [Field K], (2 : K) = 0 → ∀ d r, BlockFit K s.adj d r → 14*d ≤ 3*r

theorem simultaneous_of_compilation [Finite I] [Finite T] [Nonempty I]
    (W : β → FreeGroup α) (neg : β → Bool)
    (h : ∀ (K : Type) [Field K] (d : ℕ) [NeZero d]
      (H : Subgroup (End K (Fin d → K))ˣ), cycle ∈ H → signs ∈ H → reorder ∈ H →
      (∃ v : I → (End K (Fin d → K))ˣ, (∀ j, v j ∈ H) ∧
        ∀ t, (s.product v t)^2 = 1 ∧
        finrank K (LinearMap.range ((s.product v t).val - 1)) ≤ 1) ∧
      ((∃ v : I → (End K (Fin d → K))ˣ, (∀ j, v j ∈ H) ∧
        ∀ t, s.product v t = 1) ↔
        ∃ v : α → (End K (Fin d → K))ˣ, (∀ a, v a ∈ H) ∧ Realizes W neg 0 v)) :
    Simultaneous s W neg := by
  refine ⟨rank_profile s W neg ?_, projective_profile s W neg ?_, ?_⟩
  · intro K _ d _
    simpa using h K d ⊤ (by simp) (by simp) (by simp)
  · intro K _ d _
    exact h K d (unitary K d) (cycle_mem K d) (signs_mem K d) (reorder_mem K d)
  · intro K _ two d r
    exact s.lower_of_two two

/-- One graph, all three kinds of representation and all block sizes. -/
theorem simultaneous [Finite β] (W : β → FreeGroup α) (neg : β → Bool) :
    ∃ (I T : Type) (_ : Finite I) (_ : Finite T) (s : CycleGraph.Data I T),
      (∀ i, i ∉ s.adj i) ∧ (∀ i j, j ∈ s.adj i → i ∈ s.adj j) ∧
      Simultaneous s W neg := by
  obtain ⟨I,T,fi,ft,ni,s,h⟩ := compile_subgroup W neg
  exact ⟨I,T,fi,ft,s,s.irrefl,fun _ _ => s.symm, simultaneous_of_compilation s W neg h⟩

/-- The projective rank in the conflict convention. -/
noncomputable def projRank (K : Type) [RCLike K] : ℝ :=
  sInf {q : ℝ | ∃ d r : ℕ, 0 < d ∧ s.Projective K d r ∧ q = (r : ℝ) / d}

theorem projective_four_of_upper (K : Type) [RCLike K]
    (up : ∀ d : ℕ, 0 < d → s.Projective K d (4*d+1)) :
    projRank s K = 4 := by
  let S := {q : ℝ | ∃ d r : ℕ, 0 < d ∧ s.Projective K d r ∧ q = (r : ℝ) / d}
  have lb : ∀ q ∈ S, (4 : ℝ) ≤ q := by
    rintro _ ⟨d, r, hd, hf, rfl⟩
    apply (le_div_iff₀ (Nat.cast_pos.mpr hd : (0 : ℝ) < d)).mpr
    exact_mod_cast s.projective_lower hf
  change sInf S = 4
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    have hp := Nat.succ_pos n
    refine (csInf_le (s := S) ⟨4, lb⟩ ⟨n+1, _, hp, up _ hp, rfl⟩).trans ?_
    have hn' : (↑n + 1 : ℝ) ≠ 0 := (by exact_mod_cast hp : (0 : ℝ) < n+1).ne'
    push_cast
    rw [add_div, mul_div_cancel_right₀ _ hn']
    exact add_le_add_right hn.le _
  · exact le_csInf ⟨_, 1, _, Nat.one_pos, up _ Nat.one_pos, rfl⟩ lb

theorem projective_four {W : β → FreeGroup α} {neg : β → Bool}
    (h : ProjectiveProfile s W neg) (K : Type) [RCLike K] :
    projRank s K = 4 :=
  projective_four_of_upper s K (fun d hd => (h K d _ hd).mpr (Or.inl (Nat.lt_succ_self _)))

end RankFour.Signed
