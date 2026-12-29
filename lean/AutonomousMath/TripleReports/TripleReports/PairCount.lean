import TripleReports.Omit

/-! # A lower bound on adaptive triple queries

Only the run with every answer equal to `(1,1)` matters. Any other table
agreeing on the triples queried during this run must produce the same
estimate. If a pair is missing, shortening just that pair is invisible
even though clipping preserves the shortened length.
-/

namespace TripleReports.PairCount

variable {V : Type} {x y : V} {s : Finset (Set V)} {D : Report V → ArrayOn V}
  {Q K r : ℝ}

noncomputable def ones : Report V := fun _ _ _ => (1,1)

/-- A certificate for the run in which every answer is `(1,1)`.
The estimator may query different triples on other runs. -/
def UnitTranscript (s : Finset (Set V)) (D : Report V → ArrayOn V) : Prop :=
  ∀ T, Omit.SameOn (↑s) T ones → D T = D ones

/-- Every pair lies in some queried triple. -/
def Covers (s : Finset (Set V)) : Prop :=
  ∀ x y, x ≠ y → ∃ t ∈ s, x ∈ t ∧ y ∈ t

/-- A guarantee on the original metric at noise factor `Q`. -/
def FullAccurate (D : Report V → ArrayOn V) (Q K : ℝ) : Prop :=
  ∀ (T : Report V) (d : ArrayOn V), IsMetric d → ReportsNear Q (table d) T →
    ∀ i j, Near K (d i j) (D T i j)

private theorem shorten (xy : x ≠ y) (pos : 0 < r) (le : r ≤ 1) :
    ∃ d : ArrayOn V, IsMetric d ∧ (∀ i j, d i j ≤ 1) ∧ d x y = r ∧
      ∀ i j, i ≠ j → (i = x → j ≠ y) → (i = y → j ≠ x) → d i j = 1 := by
  classical
  let pair (i j : V) := (i = x ∧ j = y) ∨ (i = y ∧ j = x)
  let d : ArrayOn V := fun i j => if i = j then 0 else if pair i j then r else 1
  have nn (i j : V) : 0 ≤ d i j := by unfold d; split_ifs <;> linarith
  have up (i j : V) : d i j ≤ 1 := by unfold d; split_ifs <;> linarith
  have refl (i : V) : d i i = 0 := by simp [d]
  refine ⟨d,⟨nn,refl,?_,?_,?_⟩,up,?_,?_⟩
  · intro i j ne
    rw [show d i j = _ from ite_eq_right ne]
    split <;> linarith
  · intro i j
    have flip : pair i j ↔ pair j i := by unfold pair; grind
    simp only [d,eq_comm (a := i) (b := j),flip]
  · intro i j k
    by_cases ij : i = j
    · rw [ij,refl,zero_add]
    by_cases jk : j = k
    · rw [jk,refl,add_zero]
    by_cases ik : i = k
    · rw [ik,refl]
      exact add_nonneg (nn _ _) (nn _ _)
    have side : ¬pair i j ∨ ¬pair j k := by unfold pair; grind
    rcases side with h|h
    · have eq : d i j = 1 := by simp [d,ij,h]
      exact (up i k).trans (eq.ge.trans (le_add_of_nonneg_right (nn _ _)))
    have eq : d j k = 1 := by simp [d,jk,h]
    exact (up i k).trans (eq.ge.trans (le_add_of_nonneg_left (nn _ _)))
  · simp [d,pair,xy]
  intro i j ij a b
  have h : ¬pair i j := by unfold pair; grind
  simp [d,ij,h]

variable [Fintype V]

/-- An unqueried pair can have any length in `(0,1]` without changing
any queried answer. Both targets take this length at the pair. -/
theorem invisible (hn : 5 ≤ Fintype.card V) (xy : x ≠ y)
    (missing : ¬ ∃ t ∈ s, x ∈ t ∧ y ∈ t) (pos : 0 < r) (le : r ≤ 1) :
    ∃ d : ArrayOn V, IsMetric d ∧ clip d = d ∧ d x y = r ∧
      Omit.SameOn (↑s) (table d) ones := by
  classical
  have few : ({x,y} : Finset V).card < (Finset.univ : Finset V).card := by
    rw [Finset.card_pair xy,Finset.card_univ]
    omega
  obtain ⟨z,_,hz⟩ := Finset.exists_mem_notMem_of_card_lt_card few
  simp at hz
  obtain ⟨d,hd,up,eq,other⟩ := shorten xy pos le
  obtain ⟨g,hg,fixed,off,arm⟩ := Omit.star hn hd z up
  refine ⟨g,hg,fixed,(off x y (Ne.symm hz.1) (Ne.symm hz.2)).trans eq,?_⟩
  intro i j k ij ik jk member
  let t : Set V := {i,j,k}
  have unit {a b : V} (ne : a ≠ b) (ha : a ∈ t) (hb : b ∈ t) : g a b = 1 := by
    by_cases az : a = z
    · subst a
      rw [hg.symm]
      exact arm b ne.symm
    by_cases bz : b = z
    · subst b
      exact arm a ne
    rw [off a b az bz]
    apply other a b ne
    · rintro rfl rfl
      exact missing ⟨t,member,ha,hb⟩
    rintro rfl rfl
    exact missing ⟨t,member,hb,ha⟩
  have hi : i ∈ t := by simp [t]
  have hj : j ∈ t := by simp [t]
  have hk : k ∈ t := by simp [t]
  simp [table,first,middle,ones,unit ij hi hj,unit ik hi hk,unit jk hj hk]


/-- A finite guarantee for either target forces the all-unit run to
cover every pair. Only exact input tables are needed in the proof. -/
theorem covers_every_pair (hn : 5 ≤ Fintype.card V) (hq : 1 ≤ Q) (hk : 1 ≤ K)
    (run : UnitTranscript s D) (acc : FullAccurate D Q K ∨ Omit.Accurate D Q K) :
    Covers s := by
  intro x y xy
  by_contra miss
  have approx (r : ℝ) (pos : 0 < r) (le : r ≤ 1) : Near K r (D ones x y) := by
    obtain ⟨d,hd,fix,eq,same⟩ := invisible hn xy miss pos le
    have exactInput : ReportsNear Q (table d) (table d) := by
      intro i j k ij ik jk
      have self {a : ℝ} (p : 0 < a) : Near Q a a :=
        ⟨le_mul_of_one_le_left p.le hq,le_mul_of_one_le_left p.le hq⟩
      have h := table_pos hd ij ik jk
      exact ⟨self h.1,self h.2⟩
    rw [← run _ same,← eq]
    rcases acc with full | clipped
    · exact full _ _ hd exactInput x y
    have h := clipped _ _ hd exactInput x y
    rwa [fix] at h
  let t := K*K+1
  have ht : 1 ≤ t := le_add_of_nonneg_left (mul_self_nonneg _)
  have tp : 0 < t := zero_lt_one.trans_le ht
  have kp := zero_le_one.trans hk
  have h := (approx 1 zero_lt_one le_rfl).trans
    (approx t⁻¹ (inv_pos.mpr tp) (inv_le_one_of_one_le₀ ht)).symm kp kp
  have small : K*K*t⁻¹ < 1 := by
    rw [← div_eq_mul_inv,div_lt_iff₀ tp,one_mul]
    exact lt_add_one _
  exact small.not_ge h.1

/-- Count ordered pairs. Each unordered triple contributes six. -/
theorem count (size : ∀ t ∈ s, Nat.card t = 3) (cover : Covers s) :
    Fintype.card V * (Fintype.card V-1) ≤ 6*s.card := by
  classical
  let pairs (t : Set V) := t.toFinset.offDiag
  have sub : (Finset.univ : Finset V).offDiag ⊆ s.biUnion pairs := by
    intro p hp
    have ne := (Finset.mem_offDiag.mp hp).2.2
    obtain ⟨t,ht,a,b⟩ := cover p.1 p.2 ne
    exact Finset.mem_biUnion.mpr ⟨t,ht,Finset.mem_offDiag.mpr
      ⟨Set.mem_toFinset.mpr a,Set.mem_toFinset.mpr b,ne⟩⟩
  have six (t : Set V) (ht : t ∈ s) : (pairs t).card = 6 := by
    rw [show pairs t = t.toFinset.offDiag from rfl,Finset.offDiag_card,Set.toFinset_card,
      ← Nat.card_eq_fintype_card,size t ht]
  have bound := (Finset.card_le_card sub).trans Finset.card_biUnion_le
  rw [Finset.offDiag_card,Finset.card_univ,Finset.sum_const_nat six] at bound
  rw [Nat.mul_sub,Nat.mul_one,Nat.mul_comm 6]
  exact bound

/-- Adaptive triple queries require at least `n(n-1)/6` distinct
triples on the all-unit run for any finite factor at noise level `Q ≥ 1`. -/
theorem lower (hn : 5 ≤ Fintype.card V) (hq : 1 ≤ Q) (hk : 1 ≤ K)
    (size : ∀ t ∈ s, Nat.card t = 3) (run : UnitTranscript s D)
    (acc : FullAccurate D Q K ∨ Omit.Accurate D Q K) :
    Fintype.card V * (Fintype.card V-1) ≤ 6*s.card :=
  count size (covers_every_pair hn hq hk run acc)

end TripleReports.PairCount
