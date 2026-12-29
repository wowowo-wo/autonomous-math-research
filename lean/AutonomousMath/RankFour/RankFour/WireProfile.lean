import RankFour.WireOrder
import RankFour.WireProjective
import RankFour.SimultaneousRank

/-! Exact rate-four profiles on five-regular conflict graphs. -/

namespace RankFour.Wiring

open Module Signed
open scoped InnerProductSpace

variable {ι D : Type} {U : ι → Set ι} (w : Wiring U D)
  {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {d n : ℕ}

private def clique (j : D) : Fin 4 → Vertex D := ![a j false,c j 0,c j 1,c j 2]

private theorem clique_edge (j : D) {k l : Fin 4} (ne : k ≠ l) :
    clique j l ∈ w.adj (clique j k) := by
  fin_cases k <;> fin_cases l <;> first | exact (ne rfl).elim | exact Or.inl rfl |
    exact ⟨rfl,by decide⟩

private theorem four [Nonempty D] {S : Vertex D → Submodule K V}
    (fit : Fits (Single w.adj) d S) : 4*d ≤ finrank K V := by
  obtain ⟨j⟩ := ‹Nonempty D›
  let L := LinearMap.lsum K (fun i => ↥(S (clique j i))) K
    (fun i => (S (clique j i)).subtype)
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro x hx
    funext i
    apply Subtype.ext
    apply Submodule.disjoint_def.mp (fit.2 (clique j i) _ rfl) _ (x i).property
    change ∑ k, (x k).val = 0 at hx
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_eq_zero_iff_eq_neg] at hx
    rw [hx]
    apply Submodule.neg_mem
    apply Submodule.sum_mem
    intro k hk
    have edge := w.clique_edge j (Ne.symm (Finset.mem_erase.mp hk).1)
    exact (le_iSup_of_le _ (le_iSup_of_le edge le_rfl) :
      S (clique j k) ≤ ⨆ z ∈ w.adj (clique j i), S z) (x k).property
  have le := LinearMap.finrank_le_finrank_of_injective inj
  rw [finrank_pi_fintype] at le
  simpa [fit.1] using le

theorem lower [Nonempty D] [Finite D] (fit : BlockFit K w.adj d n) : 4*d ≤ n := by
  obtain ⟨_,h⟩ := blockFit_iff.mp fit
  simpa using w.four h

theorem lower_ortho [Nonempty D] {k : Type} [RCLike k] (fit : Ortho k w.adj d n) :
    4*d ≤ n := by
  obtain ⟨_,_,_,_,_,dim,rank,orth⟩ := fit
  exact (w.four (of_orthogonality rank orth)).trans_eq dim

variable {I T : Type} [Finite I] [Finite T] {s : CycleGraph.Data I T}
    {α β : Type} {W : β → FreeGroup α} {neg : β → Bool}

def Preserves [Finite D] (p : Wiring s.adj D) : Prop :=
  (∀ (k : Type) [Field k], (2 : k) ≠ 0 → ∀ d n : ℕ, 0 < d →
    (BlockFit k p.adj d n ↔ BlockFit k s.adj d n)) ∧
  (∀ (k : Type) [RCLike k], ∀ d n : ℕ, 0 < d →
    (Ortho k p.adj d n ↔ s.Projective k d n)) ∧
  ∀ (k : Type) [Field k], (2 : k) = 0 → ∀ d n : ℕ, 0 < d →
    BlockFit k p.adj d n → 4*d < n

theorem preserves [Finite D] [Nonempty D] (p : Wiring s.adj D)
    (h : Simultaneous s W neg) : Preserves p := by
  refine ⟨?_,?_,?_⟩
  · intro k _ two d n hd
    constructor
    · intro fit
      rcases (p.lower fit).eq_or_lt with eq|lt
      · subst n; exact p.block_contract fit
      · exact ((h.1 k two).2 d n hd).mpr (Or.inl lt)
    · exact fun fit => p.block_lift (s.lower_bound fit) fit
  · intro k _ d n hd
    constructor
    · intro fit
      rcases (p.lower_ortho fit).eq_or_lt with eq|lt
      · subst n; exact p.ortho_contract fit
      · exact (h.2.1 k d n hd).mpr (Or.inl lt)
    · exact fun fit => p.ortho_lift (s.projective_lower fit) fit
  · intro k _ two d n hd fit
    rcases (p.lower fit).eq_or_lt with eq|lt
    · subst n
      have := h.2.2 k two _ _ (p.block_contract fit)
      omega
    · exact lt

omit [Finite I] [Finite T] in
theorem nonisolated (g : CycleGraph.Data I T) : ∀ i, (g.adj i).Nonempty := by
  rintro (i|⟨j,⟨⟨z,b,u⟩,hz⟩⟩|t)
  · exact ⟨_, g.axis_adj ((by decide : ∀ k : Fin 4, k ≠ k+1) i)⟩
  · have eq : g.cell j (z,b,u) = Sum.inr (Sum.inl (j, ⟨(z,b,u),hz⟩)) := by
      simp [CycleGraph.Data.cell,hz]
    rw [← eq]
    exact ⟨g.cell j (z,!b,u),g.cell_adj j (Or.inl ⟨rfl,by cases b <;> simp⟩)⟩
  · exact ⟨_,g.test_adj t 0⟩

/-- For every graph in the simultaneous realization, a finite simple
five-regular conflict graph preserving the entire admissible profiles. -/
theorem regular_transfer (h : Simultaneous s W neg) :
    ∃ (J : Type) (_ : Finite J) (p : Wiring s.adj J),
      (∀ i, i ∉ p.adj i) ∧ (∀ i j, j ∈ p.adj i → i ∈ p.adj j) ∧
      (∀ i, (p.adj i).ncard = 5) ∧ Preserves p := by
  obtain ⟨p,full⟩ := exists_regular (fun _ _ => s.symm) s.irrefl (nonisolated s)
  have ne : Nonempty (Dart s.adj) := by
    obtain ⟨z,_⟩ := p.onto (s.axis 0)
    exact ⟨z⟩
  exact ⟨Dart s.adj,inferInstance,p,p.irrefl,fun _ _ => p.symm,p.regular full,preserves p h⟩

theorem simultaneous_regular [Finite β] (L : β → FreeGroup α) (sign : β → Bool) :
    ∃ (J B : Type) (_ : Finite J) (_ : Finite B) (g : CycleGraph.Data J B)
      (A : Type) (_ : Finite A) (p : Wiring g.adj A),
      (∀ i, i ∉ p.adj i) ∧ (∀ i j, j ∈ p.adj i → i ∈ p.adj j) ∧
      (∀ i, (p.adj i).ncard = 5) ∧ Simultaneous g L sign ∧ Preserves p := by
  obtain ⟨J,B,fj,fb,g,_,_,h⟩ := simultaneous L sign
  obtain ⟨A,fa,p,ir,sy,reg,ok⟩ := regular_transfer h
  exact ⟨J,B,fj,fb,g,A,fa,p,ir,sy,reg,h,ok⟩

end RankFour.Wiring
