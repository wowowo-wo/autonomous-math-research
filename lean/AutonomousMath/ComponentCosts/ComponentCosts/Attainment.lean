import ComponentCosts.Transfer
import ComponentCosts.Spectrum
import ComponentCosts.Rates

/-! The exact finite-block cost and the completeness of the additive condition. -/
namespace ComponentCosts

variable {ι K : Type} [Field K] [Finite ι] {U : ι → Set ι}

theorem blockFit_mono {d r s : ℕ} (h : BlockFit K U d r) (l : r ≤ s) :
    BlockFit K U d s := by
  obtain ⟨M,p,q,b⟩ := h
  exact ⟨M,p,q,b.trans l⟩

/-- The same finite directed instance works over every field. -/
theorem realization (M : AddSubmonoid ℕ) :
    ∃ (I : Type) (_ : Finite I) (U : I → Set I), (∀ i, i ∉ U i) ∧
    ∀ (k : Type) [Field k], fractional k U = 3 ∧ attainingSizes k U = M ∧
      ∀ (d r : ℕ), 0 < d →
        (BlockFit k U d r ↔ 3*d < r ∨ (3*d = r ∧ d ∈ M)) := by
  obtain ⟨a,b,ha,hb,L,R,hm⟩ := spectrum M
  obtain ⟨I,hI,U,hu,h⟩ := transfer L R
  refine ⟨I,hI,U,hu,?_⟩
  intro k _
  have lo (d : ℕ) (hd : 0 < d) :
      BlockFit k U d (3*d+1) ∧ ∀ r, BlockFit k U d r → 3*d ≤ r := by
    let : NeZero d := ⟨hd.ne'⟩
    exact ⟨(h k d).2.1,(h k d).1⟩
  have hit (d : ℕ) (hd : 0 < d) : BlockFit k U d (3*d) ↔ d ∈ M := by
    let : NeZero d := ⟨hd.ne'⟩
    exact (h k d).2.2.trans (hm k d)
  have fr := fractional_three lo
  refine ⟨fr,?_,?_⟩
  · ext d
    by_cases hd : d = 0
    · simp [hd]
    have pos := Nat.pos_of_ne_zero hd
    rw [mem_attainingSizes pos,fr,← hit d pos]
    constructor
    · rintro ⟨r,hr,eq⟩
      have eq' : r = 3*d := by
        exact_mod_cast (div_eq_iff (by exact_mod_cast hd : (d : ℝ) ≠ 0)).mp eq
      exact eq' ▸ hr
    · intro H
      exact ⟨3*d,H,(div_eq_iff (by exact_mod_cast hd : (d : ℝ) ≠ 0)).mpr (by simp)⟩
  · intro d r hd
    constructor
    · intro H
      rcases ((lo d hd).2 r H).eq_or_lt with eq | lt
      · subst r
        exact .inr ⟨rfl,(hit d hd).mp H⟩
      · exact .inl lt
    · rintro (lt|⟨rfl,mem⟩)
      · exact blockFit_mono (lo d hd).1 lt
      · exact (hit d hd).mpr mem

/-- Integer fractional rate, with no positive block length attaining it. -/
theorem nonattainment :
    ∃ (I : Type) (_ : Finite I) (U : I → Set I), (∀ i, i ∉ U i) ∧
      ∀ (k : Type) [Field k], fractional k U = 3 ∧
      ∀ d r : ℕ, 0 < d → (BlockFit k U d r ↔ 3*d+1 ≤ r) := by
  obtain ⟨I,hI,U,hu,h⟩ := realization ⊥
  refine ⟨I,hI,U,hu,?_⟩
  intro k _
  refine ⟨(h k).1,?_⟩
  intro d r hd
  rw [(h k).2.2 d r hd]
  have hh : d ∉ (⊥ : AddSubmonoid ℕ) := hd.ne'
  simp only [hh, and_false, or_false]
  omega

end ComponentCosts
