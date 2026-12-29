import Recover.GeoFail

/-! # Bounded lists of measured neighbors -/

namespace Recover.Geo

variable {X : Type} {S : Set (Table X)} {A d : Table X} {N N' : X → Finset X}
    {D : ℕ} {x y : X}

theorem knownSwap (hm : AllMetric S) (h : Known S x y) : Known S y x := by
  intro d hd e he
  rw [(hm d hd).symm, (hm e he).symm, h d hd e he]

/-- An edge between two incomplete rows is used for bounding only once both
rows list each other. The lists themselves need not be symmetric. -/
def Network (S : Set (Table X)) (N : X → Finset X) (x y : X) : Prop :=
  Full S x ∨ Full S y ∨ (x ∈ N y ∧ y ∈ N x)

theorem networkSymm (S : Set (Table X)) (N : X → Finset X) (u v : X) :
    Network S N u v → Network S N v u := by
  rintro (f | g | h)
  · exact Or.inr (Or.inl f)
  · exact Or.inl g
  · exact Or.inr (Or.inr h.symm)

structure State (S : Set (Table X)) (A : Table X) (D : ℕ) (N : X → Finset X) : Prop where
  bound : ∀ y, (N y).card ≤ D
  stored : ∀ y, ∀ x ∈ N y, Known S x y ∧ ¬ Full S x ∧ Charge N A S x y

theorem State.respects (st : State S A D N) (hm : AllMetric S) (ha : Ready S A)
    (hd : d ∈ S) : Respects (Network S N) A d := by
  intro u v e
  apply Eq.symm
  apply ha.fixed d hd u v
  rcases e with f | g | h
  · exact f v
  · exact knownSwap hm (g u)
  · exact (st.stored v u h.1).1

private theorem knownNeighbors (hm : AllMetric S) (ha : Ready S A)
    (hd : d ∈ S) (notFull : ¬ Full S x)
    (clear : ¬ ∃ w ∈ N x, A y w ≠ d y w) :
    ∀ w, Network S N x w → A y w = d y w := by
  intro w hw
  rcases hw with f | g | h
  · exact (notFull f).elim
  · exact ha.fixed d hd _ _ (knownSwap hm (g y))
  · exact Classical.byContradiction (fun ne => clear ⟨w, h.2, ne⟩)

theorem State.charge [Fintype X] (st : State S A D N) (hm : AllMetric S)
    (ha : Ready S A) (bad : Failed (Network S N) A x y) : Charge N A S x y := by
  intro d hd F fs cert
  by_cases hit : Hit N A d x y
  · exact Or.inl hit
  refine Or.inr ?_
  by_cases correct : A x y = d x y
  · refine Or.inr ?_
    by_cases inF : (x,y) ∈ F
    · exact Or.inl inF
    refine Or.inr ?_
    have md := hm d hd
    have xy : x ≠ y := by
      intro e
      subst y
      rcases bad with u | l
      · apply u.fails
        intro e me _
        rw [me.diag, correct, md.diag]
      · apply l.fails
        intro e me _
        rw [me.diag, correct, md.diag]
    have fx : ¬ Full S x := fun f => bad.absent (Or.inl f)
    have fy : ¬ Full S y := fun f => bad.absent (Or.inr (Or.inl f))
    have left := knownNeighbors (N := N) (y := y) hm ha hd fx (fun h => hit (Or.inr h))
    have right := knownNeighbors (N := N) (y := x) hm ha hd fy (fun h => hit (Or.inl h))
    obtain ⟨z, hz, err, err'⟩ := bad.hidden md (networkSymm S N)
      (st.respects hm ha hd) ha.symm xy correct left right fs cert inF
    exact ⟨z, hz, err, fun k => err' (ha.fixed d hd _ _ k)⟩
  · exact Or.inl correct

private theorem keep (sub : ∀ u, N u ⊆ N' u) (h : Charge N A S x y) :
    Charge N' A S x y := by
  intro d hd F fs cert
  apply Or.imp _ id (h d hd F fs cert)
  rintro (⟨w, hw, e⟩ | ⟨w, hw, e⟩)
  · exact Or.inl ⟨w, sub _ hw, e⟩
  · exact Or.inr ⟨w, sub _ hw, e⟩

variable [Fintype X]

/-- Adding one entry keeps all charges valid. A larger list can only reveal
more errors. -/
private theorem augment (st : State S A D N) (missing : x ∉ N y)
    (room : (N y).card < D) (fixed : Known S x y) (incomplete : ¬Full S x)
    (charge : Charge N A S x y) :
    ∃ N' : X → Finset X, State S A D N' ∧ (∑ v, (N v).card) < ∑ v, (N' v).card := by
  classical
  let L (v : X) := if v = y then insert x (N v) else N v
  have sub (v : X) : N v ⊆ L v := by
    dsimp [L]
    split
    · exact Finset.subset_insert _ _
    · exact Finset.Subset.refl _
  have size : (L y).card = (N y).card + 1 := by
    simp only [L, ↓reduceIte, Finset.card_insert_of_notMem missing]
  refine ⟨L, ⟨?_, ?_⟩, ?_⟩
  · intro v
    by_cases vy : v = y
    · rw [vy, size]
      exact room
    simpa [L, vy] using st.bound v
  · intro v u mem
    have old (m : u ∈ N v) : Known S u v ∧ ¬ Full S u ∧ Charge L A S u v := by
      obtain ⟨k, f, c⟩ := st.stored v u m
      exact ⟨k, f, keep sub c⟩
    by_cases vy : v = y
    · subst v
      simp only [L, ↓reduceIte, Finset.mem_insert] at mem
      rcases mem with rfl | h
      · exact ⟨fixed, incomplete, keep sub charge⟩
      · exact old h
    exact old (by simpa [L, vy] using mem)
  · apply Finset.sum_lt_sum (fun v _ => Finset.card_le_card (sub v))
    exact ⟨y, Finset.mem_univ y, by omega⟩

/-- Maximize the total number of stored entries. Any further eligible entry
must belong to a row at the degree threshold. -/
theorem maximal (S : Set (Table X)) (A : Table X) (hD : 1 ≤ D) :
    ∃ N : X → Finset X, State S A D N ∧
      ∀ x y, x ∉ N y → Known S x y → ¬ Full S x → Charge N A S x y → (N y).card = D := by
  classical
  let states := Finset.univ.filter (State S A D)
  have mem (N : X → Finset X) : N ∈ states ↔ State S A D N := by
    simp [states]
  have start : states.Nonempty := by
    refine ⟨fun _ => ∅, (mem _).mpr ⟨?_, ?_⟩⟩
    · intro y
      exact (Finset.card_empty (α := X)).le.trans ((Nat.zero_le 1).trans hD)
    · simp
  obtain ⟨N, hs, best⟩ := states.exists_max_image (fun L => ∑ v, (L v).card) start
  have st := (mem N).mp hs
  refine ⟨N, st, ?_⟩
  intro x y missing known inc ch
  apply le_antisymm (st.bound y)
  by_contra! lt
  obtain ⟨L, sl, larger⟩ := augment st missing lt known inc ch
  exact larger.not_ge (best L ((mem L).mpr sl))

end Recover.Geo
