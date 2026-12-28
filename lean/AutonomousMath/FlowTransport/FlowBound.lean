import FlowGreedy
import FlowTriangles

/-!
# Existence and size of the separating family

After the singleton tests, every new test has a tight triangle at
each terminal. The resulting packing bound limits the number of
additions. For two terminals, one coordinate suffices directly.
-/

noncomputable section
namespace FlowSelection
open FlowLift FlowTrim FlowPacking

variable {A V E : Type}

/-- An upper bound on the number of additions after initialization. -/
def testBound (k : ℕ) (η : ℝ) : ℝ :=
  (k : ℝ) ^ (2 * k) * (3 * (k : ℝ)) ^ (3 * k) *
    (20 / Real.sqrt η) ^ (k.choose 2 - k - 1)

section
variable [LinearOrder A]

/-- The diagonal is never queried, so use an arbitrary coordinate on it. -/
def edge (p : Coord A) (a b : A) : Coord A :=
  if h : a < b then ⟨(a,b),h⟩ else if h : b < a then ⟨(b,a),h⟩ else p

theorem encode_edge (p : Coord A) {q : DistFn A} (hq : IsPseudo q)
    {a b : A} (hab : a ≠ b) : encode q (edge p a b) = q a b := by
  rcases lt_or_gt_of_ne hab with h | h
  · simp [edge, encode, h]
  · simp [edge, encode, h, h.not_gt, hq.symm b a]

theorem cut_edge (p : Coord A) (z a b : A) (hab : a ≠ b) :
    encode (cut z) (edge p a b) = if z = a ∨ z = b then 1 else 0 := by
  rw [encode_edge p (cut_pseudo z) hab]
  by_cases h : z = a
  · subst z
    simp [cut, line, flag, hab.symm]
  by_cases hb : z = b
  · subst z
    simp [cut, line, flag, hab]
  simp [cut, line, flag, h, Ne.symm h, hb, Ne.symm hb]

end

variable [Fintype A] [Fintype E] (G : Graph A V E) (hi : Function.Injective G.label)
variable {η : ℝ}

theorem Run.length_le (hc : ∀ x y, (G.network hi).Linked x y)
    (hk : 3 ≤ Fintype.card A) (hη : 0 < η) (hu : η ≤ 1) (n : ℕ)
    (H : Run G hi η n) : (n : ℝ) ≤ testBound (Fintype.card A) η := by
  let : LinearOrder A := LinearOrder.lift' (Fintype.equivFin A) (Fintype.equivFin A).injective
  have : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  let a := Classical.choice this
  obtain ⟨b,hb⟩ := Fintype.exists_ne_of_one_lt_card (show 1 < Fintype.card A by omega) a
  have hex : Nonempty (Coord A) := by
    rcases lt_or_gt_of_ne hb with h | h
    · exact ⟨⟨(b,a),h⟩⟩
    · exact ⟨⟨(a,b),h⟩⟩
  obtain ⟨p⟩ := hex
  have h := H.greedy.trimmed_bound hη hu (fun i _ => (H.step i).pseudo.nonneg _ _)
    (edge p) (fun z => encode (cut z)) (cut_edge p)
  have ht : ∀ i a, ∃ b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      encode (H.step i).q (edge p a b) + encode (H.step i).q (edge p a c) -
      encode (H.step i).q (edge p b c) = 0 := by
    intro i a
    obtain ⟨b,c,hb,hc',hbc,he⟩ := ((H.step i).trimmed hc hk hη).tight a
    refine ⟨b,c,hb.symm,hc'.symm,hbc,?_⟩
    have hq := (H.step i).pseudo
    rw [encode_edge p hq hb.symm, encode_edge p hq hc'.symm, encode_edge p hq hbc, he, sub_self]
  specialize h ht
  rw [Fintype.card_fin, card_coord] at h
  exact h

theorem exists_tests (hc : ∀ x y, (G.network hi).Linked x y)
    (hk : 2 ≤ Fintype.card A) (hη : 0 < η) (hu : η ≤ 1) :
    ∃ n : ℕ, ∃ ρ : A ⊕ Fin n → PM V,
      (n : ℝ) ≤ testBound (Fintype.card A) η ∧
      sufficient G ρ η ∧ (∀ i, cost G (ρ i) = 1) ∧
      ∀ a b, a ≠ b → 0 < (ρ (.inl a)).d (G.label a) (G.label b) := by
  by_cases h : 3 ≤ Fintype.card A
  · exact exists_of_bound G hi hc hk hη (Run.length_le G hi hc h hη hu)
  obtain ⟨n,ρ,hn,hs⟩ := exists_tests_basic G hi hc hk hη hu
  refine ⟨n,ρ,hn.trans ?_,hs⟩
  rw [show Fintype.card A = 2 by omega, testBound, Nat.choose_self]
  norm_num

/-- The cardinality counts the singleton tests as well as all additions.
Every ambient test has unit cost. Its terminal restriction therefore
lies in the budget ball, and the initial tests separate every pair. -/
theorem exists_small_family (hc : ∀ x y, (G.network hi).Linked x y)
    (hk : 2 ≤ Fintype.card A) (hη : 0 < η) (hu : η ≤ 1) :
    ∃ n : ℕ, ∃ ρ : A ⊕ Fin n → PM V,
      (Fintype.card (A ⊕ Fin n) : ℝ) ≤
        (34560 : ℝ) ^ (Fintype.card A ^ 2) *
          (1 / Real.sqrt η) ^ ((Fintype.card A).choose 2 - Fintype.card A - 1) ∧
      sufficient G ρ η ∧ (∀ i, cost G (ρ i) = 1) ∧
      ∀ a b, a ≠ b → 0 < (ρ (.inl a)).d (G.label a) (G.label b) := by
  obtain ⟨n,ρ,hn,hs⟩ := exists_tests G hi hc hk hη hu
  refine ⟨n,ρ,?_,hs⟩
  have hm (k : ℕ) : k.choose 2 - k - 1 ≤ k ^ 2 := by
    rw [Nat.choose_two_right, pow_two]
    have h := Nat.mul_le_mul_left k (Nat.sub_le k 1)
    omega
  rw [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
  exact (add_le_add le_rfl hn).trans (absorb_constants _ _ hk (hm _) hη hu)

end FlowSelection
end

#print axioms FlowSelection.Run.length_le
#print axioms FlowSelection.exists_tests
#print axioms FlowSelection.exists_small_family
