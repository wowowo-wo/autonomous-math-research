import RankFour.VisibleWord
import RankFour.FiniteModel

/-! A finite-group witness is equivalent to finite attainment.
The signed assignment is exact at every even size at least the group order.
No reduction from an external undecidability theorem is used here. -/

namespace RankFour.Visible

open Module Signed

variable {α β : Type} (R : β → FreeGroup α) (w : FreeGroup α)

def Survives : Prop :=
  ∃ (Q : Type) (_ : Group Q) (_ : Fintype Q) (v : α → Q),
    (∀ b, FreeGroup.lift v (R b) = 1) ∧ FreeGroup.lift v w ≠ 1

theorem detected [Finite α] {K : Type} [Field K] {d : ℕ} [NeZero d] (two : (2 : K) ≠ 0)
    (sol : Solvable (system R w) negative K d) : Even d ∧ Survives R w := by
  obtain ⟨even,v,rel,ne⟩ := necessary R w two sol
  exact ⟨even,finite_model R w v rel ne⟩

variable {I T : Type} [Finite I] [Finite T] (s : CycleGraph.Data I T)

/-- Existence in one model. In the first disjunct the field is unrestricted. -/
def AnyModel (d : ℕ) : Prop :=
  (∃ (K : Type) (_ : Field K), BlockFit K s.adj d (4*d)) ∨
  (∃ (K : Type) (_ : RCLike K), s.Projective K d (4*d))

/-- Simultaneous attainment at the same size including both inner-product models. -/
def AllModels (d : ℕ) : Prop :=
  (∀ (K : Type) [Field K], (2 : K) ≠ 0 → BlockFit K s.adj d (4*d)) ∧
  ∀ (K : Type) [RCLike K], s.Projective K d (4*d)

theorem any_detects [Finite α] (h : Simultaneous s (system R w) negative)
    {d : ℕ} (hd : 0 < d) (att : AnyModel s d) : Even d ∧ Survives R w := by
  let : NeZero d := ⟨hd.ne'⟩
  rcases att with ⟨K,field,fit⟩|⟨K,rc,fit⟩
  · by_cases two : (2 : K) = 0
    · have := h.2.2 K two _ _ fit
      omega
    · have sol := ((h.1 K two).2 d _ hd).mp fit
      exact detected R w two (sol.resolve_left (lt_irrefl _)).2
  · have sol := (h.2.1 K d _ hd).mp fit
    obtain ⟨v,_,ok⟩ := (sol.resolve_left (lt_irrefl _)).2
    exact detected R w (K := K) (by norm_num) ⟨v,ok⟩

theorem all_of_group (h : Simultaneous s (system R w) negative)
    {Q : Type} [Group Q] [Fintype Q] (v : α → Q)
    (rel : ∀ b, FreeGroup.lift v (R b) = 1) (seen : FreeGroup.lift v w ≠ 1)
    {d : ℕ} (hd : Fintype.card Q ≤ d) (even : Even d) : AllModels s d := by
  have pos := lt_of_lt_of_le (Fintype.card_pos (α := Q)) hd
  constructor
  · intro K _ two
    apply ((h.1 K two).2 d _ pos).mpr
    obtain ⟨u,_,eq⟩ := sufficient R w v rel seen hd even
      (⊤ : Subgroup (End K (Fin d → K))ˣ) (by simp) (by simp)
    exact Or.inr ⟨rfl,u,eq⟩
  · intro K _
    apply (h.2.1 K d _ pos).mpr
    exact Or.inr ⟨rfl,sufficient R w v rel seen hd even (unitary K d)
      (permRep_mem K) (flip_mem K)⟩

/-- One finite graph for the given presentation and word. If the word
survives, the same sufficient threshold works in every admissible model.
If it dies, no field or projective model attains four at any positive size. -/
theorem transfer [Finite α] [Finite β] :
    ∃ (J B : Type) (_ : Finite J) (_ : Finite B) (g : CycleGraph.Data J B),
      (∀ i, i ∉ g.adj i) ∧ (∀ i j, j ∈ g.adj i → i ∈ g.adj j) ∧
      Simultaneous g (system R w) negative ∧
      (∀ d : ℕ, 0 < d → AnyModel g d → Even d ∧ Survives R w) ∧
      (Survives R w ↔ ∃ d : ℕ, 0 < d ∧ AnyModel g d) ∧
      (Survives R w ↔ ∃ n : ℕ, ∀ d ≥ n, Even d → AllModels g d) := by
  obtain ⟨J,B,fj,fb,g,irr,sym,h⟩ := simultaneous (system R w) negative
  have pos : Survives R w → ∃ n : ℕ, ∀ d ≥ n, Even d → AllModels g d := by
    rintro ⟨Q,_,_,v,rel,seen⟩
    exact ⟨Fintype.card Q, fun _ hd he => all_of_group R w g h v rel seen hd he⟩
  have one : (∃ n : ℕ, ∀ d ≥ n, Even d → AllModels g d) →
      ∃ d : ℕ, 0 < d ∧ AnyModel g d := by
    rintro ⟨n,hn⟩
    have both := hn ((n+1)+(n+1)) (by omega) ⟨n+1,rfl⟩
    exact ⟨_,by omega,Or.inl ⟨ℚ,inferInstance,both.1 ℚ (by norm_num)⟩⟩
  have rev : (∃ d : ℕ, 0 < d ∧ AnyModel g d) → Survives R w := by
    rintro ⟨d,hd,att⟩
    exact (any_detects R w g h hd att).2
  exact ⟨J,B,fj,fb,g,irr,sym,h,fun _ => any_detects R w g h,
    ⟨one ∘ pos,rev⟩,⟨pos,rev ∘ one⟩⟩

end RankFour.Visible
