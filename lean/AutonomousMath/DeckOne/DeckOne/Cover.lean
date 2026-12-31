import DeckOne.Count

/-! A structural version of the argument. The free positions in each
subcube obey a specified stopping rule. -/
namespace DeckOne
open Finset
open scoped Classical
noncomputable section

variable {I X Y : Type} {T : Triple X} {D : Data T I Y}
variable {U E : Finset X} {A : X → X → Prop} {t b k : ℕ} {F : Finset I}

abbrev Cell (X : Type) := Finset X × Finset X

def Covers (D : Data T I Y) (E : Finset X) (P : Finset X → Prop)
    (F : Finset I) (C : Finset (Cell X)) : Prop :=
  ∀ i ∈ F, ∃ c ∈ C, c.1 ⊆ E ∧ P c.1 ∧
    ∀ x ∈ E, x ∉ c.1 → (D.yes i x ↔ x ∈ c.2)

variable [Fintype Y] {P : Finset X → Prop}

theorem Valid.cover (v : Valid D E F U A t)
    (rich : ∀ W ⊆ E, ¬ P W → ∃ a ∈ W, b ≤ (W.filter fun f => ∃ g ∈ W, T.Rel a f g).card)
    (scale : b ≤ t*t) (e : U ⊆ E) (cost : budget t A U < (k+1)*b) :
    ∃ C : Finset (Cell X), C.card ≤ (U.card * Fintype.card Y + 1)^k ∧ Covers D E P F C := by
  induction U using Finset.strongInductionOn generalizing k F A with
  | _ U ih =>
    by_cases small : P U
    · by_cases z : F.Nonempty
      · obtain ⟨j,hj⟩ := z
        refine ⟨{(U,E.filter (D.yes j))},?_,?_⟩
        · rw [card_singleton]
          exact Nat.pow_pos (by omega)
        intro i hi
        refine ⟨_,mem_singleton_self _,e,small,?_⟩
        intro x hx hu
        exact (v.fixed x hx hu i hi j hj).trans (by simp [hx])
      · exact ⟨∅,by simp,fun i hi => False.elim (z ⟨i,hi⟩)⟩
    obtain ⟨p,hp,V,B,sub,lt,drop,valid⟩ := v.pivot scale (rich U e small)
    have er := erase_subset p U
    obtain ⟨C,neg,off⟩ := ih _ (erase_ssubset hp) (v.negative p)
      (er.trans e) (show budget t A (U.erase p) < (k+1)*b by
        have := v.safe.remove er
        omega)
    have u : U.card = (U.erase p).card + 1 := by rw [card_erase_add_one hp]
    cases k with
    | zero => simp at cost; omega
    | succ k =>
      have lower : budget t B V < (k+1)*b := by
        rw [Nat.add_mul (k+1),Nat.one_mul] at cost
        omega
      have pos := fun y => ih V ⟨sub,fun h => lt.not_ge (card_le_card h)⟩ (valid y)
        (sub.trans e) lower
      choose R size on using pos
      refine ⟨C ∪ univ.biUnion R,?_,?_⟩
      · have sums : (∑ y, (R y).card) ≤ Fintype.card Y *
            ((U.erase p).card * Fintype.card Y + 1)^k := by
          have h := sum_le_sum (s := (univ : Finset Y)) (fun y _ => size y)
          rw [sum_const_nat (fun _ _ => rfl),card_univ] at h
          exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
            (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _) _))
        apply (card_union_le _ _).trans
        apply (Nat.add_le_add neg (card_biUnion_le.trans sums)).trans
        rw [u]
        simpa only [mul_one] using add_branch (Fintype.card Y) (U.erase p).card 1 k
      intro i hi
      by_cases q : D.yes i p
      · obtain ⟨c,hc,h⟩ := on (D.label i p) i (mem_filter.mpr ⟨hi,q,rfl⟩)
        exact ⟨c,mem_union_right _ (mem_biUnion.mpr ⟨_,mem_univ _,hc⟩),h⟩
      · obtain ⟨c,hc,h⟩ := off i (mem_filter.mpr ⟨hi,q⟩)
        exact ⟨c,mem_union_left _ hc,h⟩

theorem covering (D : Data T I Y) (F : Finset I)
    (rich : ∀ W ⊆ E, ¬ P W → ∃ a ∈ W, b ≤ (W.filter fun f => ∃ g ∈ W, T.Rel a f g).card)
    (scale : b ≤ t*t) (bp : 0 < b)
    (inj : ∀ i ∈ F, ∀ j ∈ F, (∀ x ∈ E, D.yes i x ↔ D.yes j x) → i = j) :
    ∃ C : Finset (Cell X), C.card ≤
      (E.card * Fintype.card Y + 1)^(E.card*(3*t)/b) ∧ Covers D E P F C := by
  have v : Valid D E F E (fun _ _ => False) t :=
    ⟨⟨fun _ _ => Iff.rfl,fun _ _ => by simp [near]⟩,
      fun _ _ _ _ _ _ _ => id, fun _ _ _ _ h => h.elim,
      fun _ h k => False.elim (k h),inj⟩
  apply v.cover rich scale (Subset.refl E)
  exact (Nat.sub_le _ _).trans_lt
    ((Nat.div_lt_iff_lt_mul bp).mp (Nat.lt_succ_self _))

end
end DeckOne
