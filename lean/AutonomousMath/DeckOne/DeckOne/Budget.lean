import DeckOne.Basic

/-! Bookkeeping for auxiliary graphs. The potential loses at least t
per deleted vertex even after both orientations of lost links are charged. -/

namespace DeckOne
open Finset
open scoped Classical
noncomputable section

variable {X : Type}

def near (A : X → X → Prop) (U : Finset X) (x : X) := U.filter (A x)
def pairs (A : X → X → Prop) (S U : Finset X) := ∑ x ∈ S, (near A U x).card
def budget (t : ℕ) (A : X → X → Prop) (U : Finset X) := U.card*(3*t) - pairs A U U

structure Safe (A : X → X → Prop) (U : Finset X) (t : ℕ) : Prop where
  sym : ∀ x y, A x y ↔ A y x
  cap : ∀ x ∈ U, (near A U x).card ≤ t

variable {A : X → X → Prop} {U V : Finset X} {t : ℕ}

theorem Safe.restrict (s : Safe A U t) (sub : V ⊆ U) : Safe A V t := by
  refine ⟨s.sym,fun x hx => ?_⟩
  exact (card_le_card (filter_subset_filter _ sub)).trans (s.cap x (sub hx))

theorem Safe.limit (s : Safe A U t) {W : Finset X} (sub : W ⊆ U) :
    pairs A W U ≤ W.card*t := by
  rw [pairs,← sum_const_nat (s := W) (f := fun _ => t) (fun _ _ => rfl)]
  exact sum_le_sum fun x hx => s.cap x (sub hx)

theorem Safe.exchange (s : Safe A U t) (W V : Finset X) :
    pairs A W V = pairs A V W := by
  have eq (x : X) (Z : Finset X) :
      (near A Z x).card = ∑ y ∈ Z, if A x y then 1 else (0:ℕ) := by
    rw [← sum_filter, sum_const_nat (m := 1) (fun _ _ => rfl),Nat.mul_one]
    rfl
  simp only [pairs,eq]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [s.sym y x]

theorem Safe.remove (s : Safe A U t) (sub : V ⊆ U) :
    budget t A V + (U \ V).card * t ≤ budget t A U := by
  have del : U \ V ⊆ U := sdiff_subset
  have dec : pairs A (U \ V) U + pairs A V U = pairs A U U := sum_sdiff sub
  have cross : pairs A (U \ V) V + pairs A V V = pairs A V U := by
    rw [s.exchange V U]
    exact sum_sdiff sub
  have l₁ := s.limit del
  have l₂ : pairs A (U \ V) V ≤ (U \ V).card * t := by
    apply le_trans _ l₁
    exact sum_le_sum fun _ _ => card_le_card (filter_subset_filter _ sub)
  have l₃ := (s.restrict sub).limit (Subset.refl V)
  have u : U.card * t = (U \ V).card * t + V.card*t := by
    rw [← Nat.add_mul,card_sdiff_add_card_eq_card sub]
  unfold budget
  simp only [show ∀ x, x*(3*t) = x*t*3 from fun x => by ac_rfl]
  omega

variable {T : Triple X}

def extend (T : Triple X) (A : X → X → Prop) (a : X) (x y : X) :=
  A x y ∨ T.Rel a x y

theorem Safe.extend_safe (s : Safe A U t) (low : ∀ x ∈ U, (near A U x).card < t)
    (T : Triple X) (a : X) : Safe (extend T A a) U t := by
  constructor
  · exact fun x y => or_congr (s.sym x y) ⟨T.swap,T.swap⟩
  intro x hx
  have unique : (U.filter fun y => T.Rel a x y).card ≤ 1 := by
    apply card_le_one.mpr
    intro y hy z hz
    exact T.unique (mem_filter.mp hy).2 (mem_filter.mp hz).2
  have sub : near (extend T A a) U x ⊆ near A U x ∪ U.filter (fun y => T.Rel a x y) := by
    intro y hy
    obtain ⟨hu,h|h⟩ := mem_filter.mp hy
    · exact mem_union_left _ (mem_filter.mpr ⟨hu,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hu,h⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (by
    have := low x hx
    omega))

theorem extend_drop {a : X} {b : ℕ} (s : Safe (extend T A a) U t)
    (fresh : ∀ x ∈ U, ∀ y ∈ U, T.Rel a x y → ¬ A x y)
    (many : b ≤ (U.filter fun x => ∃ y ∈ U, T.Rel a x y).card) :
    budget t (extend T A a) U + b ≤ budget t A U := by
  have inc : pairs A U U + (U.filter fun x => ∃ y ∈ U, T.Rel a x y).card ≤
      pairs (extend T A a) U U := by
    have eq (W : Finset X) : W.card = ∑ _ ∈ W, 1 := by simp
    rw [eq (U.filter _),sum_filter,pairs,← sum_add_distrib]
    refine sum_le_sum fun x hx => ?_
    have sub : near A U x ⊆ near (extend T A a) U x :=
      fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1,Or.inl (mem_filter.mp hy).2⟩
    split
    · next h =>
      obtain ⟨y,hy,h⟩ := h
      exact card_lt_card ⟨sub,fun rev =>
        fresh x hx y hy h (mem_filter.mp (rev (mem_filter.mpr ⟨hy,Or.inr h⟩))).2⟩
    · simpa using card_le_card sub
  have lim := s.limit (Subset.refl U)
  have mul : U.card*(3*t) = U.card*t*3 := by ac_rfl
  unfold budget
  omega

end
end DeckOne
