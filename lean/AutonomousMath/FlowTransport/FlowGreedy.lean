import FlowSelection
import FlowPacking

/-!
Passing from oriented demands to one coordinate per unordered pair.
The use of an auxiliary order is confined to the proof.
-/

noncomputable section
namespace FlowSelection
open Finset FlowLift FlowTrim FlowPacking

variable {A V E : Type}

abbrev Coord (A : Type) [LinearOrder A] := {p : A × A // p.1 < p.2}

section
variable [LinearOrder A]

def encode (q : DistFn A) (p : Coord A) := q p.val.1 p.val.2

def weights (y : DistFn A) (p : Coord A) := y p.val.1 p.val.2 + y p.val.2 p.val.1

variable [Fintype A]

lemma sum_upper {M : Type} [AddCommMonoid M] (f : A → A → M)
    (hd : ∀ a, f a a = 0) :
    ∑ p : Coord A, (f p.val.1 p.val.2 + f p.val.2 p.val.1) = ∑ a, ∑ b, f a b := by
  rw [← sum_subtype (p := fun p : A × A => p.1 < p.2)
    (univ.filter fun p : A × A => p.1 < p.2) (by simp)
    (fun p => f p.1 p.2 + f p.2 p.1), sum_filter, Fintype.sum_prod_type]
  have he (a b : A) : (if a < b then f a b + f b a else 0) =
      (if a < b then f a b else 0) + (if a < b then f b a else 0) := by
    split <;> simp
  simp only [he, sum_add_distrib]
  rw [sum_comm (f := fun a b => if a < b then f b a else 0), ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  rcases lt_trichotomy a b with h | h | h
  · simp [h, h.not_gt]
  · subst b
    simp [hd]
  · simp [h, h.not_gt]

lemma card_coord (A : Type) [LinearOrder A] [Fintype A] :
    Fintype.card (Coord A) = (Fintype.card A).choose 2 := by
  let f (a b : A) := if b ≠ a then (1 : ℕ) else 0
  have h := sum_upper f (fun a => by simp [f])
  have hl (p : Coord A) : f p.val.1 p.val.2 + f p.val.2 p.val.1 = 2 := by
    simp [f, p.property.ne, p.property.ne']
  have hr (a : A) : ∑ b, f a b = Fintype.card A - 1 := by
    unfold f
    rw [← sum_filter, filter_ne', sum_const, card_erase_of_mem (mem_univ a), card_univ]
    simp
  simp only [hl, hr, sum_const, card_univ, smul_eq_mul] at h
  rw [Nat.choose_two_right]
  omega

theorem pair_eq (y : DistFn A) {q : DistFn A} (hq : IsPseudo q) :
    pair (weights y) (encode q) = pairing y q := by
  unfold pair pairing
  rw [← sum_upper (fun a b => y a b * q a b) (fun a => by simp [hq.refl])]
  refine sum_congr rfl fun p _ => ?_
  rw [weights, encode, add_mul, hq.symm p.val.2 p.val.1]

end

section
variable [Fintype A] [Fintype E]
variable {G : Graph A V E} {hi : Function.Injective G.label} {η : ℝ} {n : ℕ}

/-- Terminal coordinates of a selected ambient metric. -/
def Step.q (s : Step G hi η) := (G.network hi).restrict s.d.d

theorem Step.pseudo (s : Step G hi η) : IsPseudo s.q := s.d.isPseudo.pull G.label

theorem Step.unit_le (s : Step G hi η) : (G.network hi).phi s.q ≤ 1 :=
  ((G.network hi).phi_le_cost ((G.network hi).restrict_extends s.d.isPseudo)).trans s.unit.le

theorem Step.trimmed (s : Step G hi η) (hc : ∀ x y, (G.network hi).Linked x y)
    (hk : 3 ≤ Fintype.card A) (hη : 0 < η) : Trimmed hk s.q :=
  (G.network hi).greedy_trimmed hk (fun _ _ => hc _ _) s.y s.pseudo s.unit_le
    s.maximizes ((lt_add_of_pos_right 1 hη).trans s.violates) s.cuts

theorem Run.greedy [LinearOrder A] (H : Run G hi η n) :
    Greedy η (encode '' (G.network hi).terminalBall)
      (fun i => weights (H.step i).y) (fun i => encode (H.step i).q) where
  nonneg i d := add_nonneg ((H.step i).nonneg _ _) ((H.step i).nonneg _ _)
  mem i := ⟨_,⟨(H.step i).pseudo,(H.step i).unit_le⟩,rfl⟩
  maximizes i p hp := by
    obtain ⟨q,⟨hq,hu⟩,rfl⟩ := hp
    rw [pair_eq _ hq, pair_eq _ (H.step i).pseudo]
    exact (H.step i).maximizes _ hq hu
  violates i := by
    rw [pair_eq _ (H.step i).pseudo]
    exact (H.step i).violates
  earlier i j hij := by
    rw [pair_eq _ (H.step i).pseudo]
    exact H.earlier i j hij

end

variable [Fintype A] [Fintype E] (G : Graph A V E) (hi : Function.Injective G.label)
variable {η : ℝ}

/-- A first size bound independent of the tight-triangle construction. -/
theorem exists_tests_basic (hc : ∀ x y, (G.network hi).Linked x y)
    (hk : 2 ≤ Fintype.card A) (hη : 0 < η) (hu : η ≤ 1) :
    ∃ n : ℕ, ∃ ρ : A ⊕ Fin n → PM V,
      (n : ℝ) ≤ (20 / Real.sqrt η) ^ ((Fintype.card A).choose 2 - 1) ∧
      sufficient G ρ η ∧ (∀ i, cost G (ρ i) = 1) ∧
      ∀ a b, a ≠ b → 0 < (ρ (.inl a)).d (G.label a) (G.label b) := by
  let : LinearOrder A := LinearOrder.lift' (Fintype.equivFin A) (Fintype.equivFin A).injective
  apply exists_of_bound G hi hc hk hη
  intro n H
  have h := H.greedy.coordinate_bound hη hu (fun i _ => (H.step i).pseudo.nonneg _ _)
  rwa [Fintype.card_fin, card_coord] at h

end FlowSelection
end

#print axioms FlowSelection.card_coord
#print axioms FlowSelection.Run.greedy
#print axioms FlowSelection.exists_tests_basic
