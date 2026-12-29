import Multicoloring.Palette

/-! Color witnesses for three-axis comparisons and addition with slack.
The extra colors are available to every mixed vertex. -/

namespace Multicoloring.Arithmetic.Color

open Finset

abbrev X (d s : ℕ) := (Fin 3 × Fin d) ⊕ Fin s

variable {d : ℕ} (s : ℕ) (A B C : Finset (Fin d))

def cell (i : Fin 3) (A : Finset (Fin d)) : Finset (X d s) :=
  A.map ⟨fun x => Sum.inl (i,x), by simp [Function.Injective]⟩

def extra (d : ℕ) : Finset (X d s) :=
  univ.map ⟨Sum.inr,Sum.inr_injective⟩

def q (A : Finset (Fin d)) (i j : Fin 3) := cell s i Aᶜ ∪ cell s j A

@[simp] theorem mem_cell (i j : Fin 3) (x : Fin d) :
    Sum.inl (j,x) ∈ cell s i A ↔ i=j ∧ x ∈ A := by
  rw [cell,mem_map]
  change (∃ a ∈ A, (Sum.inl (i,a) : X d s) = Sum.inl (j,x)) ↔ _
  simp [and_comm]

@[simp] theorem mem_other (i : Fin 3) (x : Fin s) : Sum.inr x ∉ cell s i A := by simp [cell]

@[simp] theorem mem_extra (x : Fin 3 × Fin d) : Sum.inl x ∉ extra s d := by simp [extra]

@[simp] theorem card_cell (i : Fin 3) : (cell s i A).card = A.card := card_map _

@[simp] theorem card_extra : (extra s d).card = s := by simp [extra]

theorem sep {i j : Fin 3} (ne : i ≠ j) : Disjoint (cell s i A) (cell s j B) := by
  apply disjoint_left.mpr
  rintro (⟨a,x⟩|z) ha hb <;> simp at ha hb
  exact ne (ha.1.trans hb.1.symm)

theorem card_q {i j : Fin 3} (ne : i ≠ j) : (q s A i j).card = d := by
  rw [q, card_union_of_disjoint (sep _ _ _ ne), card_cell,card_cell,card_compl,
      Fintype.card_fin,Nat.sub_add_cancel (by simpa using card_le_univ A)]

theorem opposite (i j : Fin 3) (ne : i ≠ j) : Disjoint (q s A i j) (q s A j i) := by
  apply disjoint_left.mpr
  rintro (⟨a,x⟩|z) ha hb <;> simp [q] at ha hb
  grind

theorem triangle {i j k : Fin 3} (ne : i ≠ j) (ne' : j ≠ k) (_diff : i ≠ k) :
    Disjoint (q s A i j) (q s A j k) := by
  apply disjoint_left.mpr
  rintro (⟨a,x⟩|z) ha hb <;> simp [q] at ha hb
  grind

theorem compare (le : B.card ≤ A.card) :
    ∃ P : Finset (X d s), P.card = d ∧
      P ⊆ cell s 0 univ ∪ cell s 1 univ ∧
      Disjoint P (q s A 0 2) ∧ Disjoint P (q s B 2 1) := by
  have h : d ≤ (cell s 0 A ∪ cell s 1 Bᶜ).card := by
    rw [card_union_of_disjoint (sep _ _ _ (by decide)),card_cell,card_cell,
      card_compl,Fintype.card_fin]
    omega
  obtain ⟨P,hP,card⟩ := le_card_iff_exists_subset_card.mp h
  refine ⟨P,card,hP.trans ?_,Disjoint.mono_left hP ?_,Disjoint.mono_left hP ?_⟩
  · rintro (⟨i,x⟩|z) ha <;> simp at ha ⊢
    grind
  all_goals
    apply disjoint_left.mpr
    rintro (⟨a,x⟩|z) ha hb <;> simp [q] at ha hb
    grind

theorem add_edges (ac : A ⊆ C) (bc : B ⊆ C) (ab : Disjoint A B) :
    Disjoint (q s A 2 0) (q s C 0 1) ∧
    Disjoint (q s B 2 0) (q s C 0 1) ∧
    Disjoint (q s A 1 0) (q s B 2 0) := by
  have u := disjoint_left.mp ab
  refine ⟨?_,?_,?_⟩ <;> apply disjoint_left.mpr <;>
    rintro (⟨a,x⟩|z) ha hb <;> simp [q] at ha hb <;> grind

theorem mix (ac : A ⊆ C) (bc : B ⊆ C) (ab : Disjoint A B)
    (le : C.card ≤ A.card + B.card + s) :
    ∃ P : Finset (X d s), P.card = d ∧ Disjoint P (q s A 0 2) ∧
      Disjoint P (q s C 0 1) ∧ Disjoint P (q s B 2 0) := by
  have sp (i : Fin 3) (Y : Finset (Fin d)) : Disjoint (cell s i Y) (extra s d) := by
    apply disjoint_left.mpr
    rintro (⟨i,x⟩|z) ha hb <;> simp at ha hb
  have h : d ≤ (cell s 0 A ∪ cell s 1 Cᶜ ∪ cell s 2 B ∪ extra s d).card := by
    rw [card_union_of_disjoint (disjoint_union_left.mpr
        ⟨disjoint_union_left.mpr ⟨sp _ _,sp _ _⟩,sp _ _⟩),
        card_union_of_disjoint (disjoint_union_left.mpr
          ⟨sep _ _ _ (by decide),sep _ _ _ (by decide)⟩),
        card_union_of_disjoint (sep _ _ _ (by decide)),card_cell,card_cell,card_cell,
        card_extra,card_compl,Fintype.card_fin]
    omega
  obtain ⟨P,hP,card⟩ := le_card_iff_exists_subset_card.mp h
  have u := disjoint_left.mp ab
  refine ⟨P,card,?_,?_,?_⟩ <;> apply Disjoint.mono_left hP <;>
    apply disjoint_left.mpr <;> rintro (⟨a,x⟩|z) ha hb <;> simp [q] at ha hb <;> grind

/-- One extra position can be shared between any number of these tests.
The three local variables may be copied using the two comparison tests. -/
theorem add {a b c : ℕ} (lo : a+b ≤ c) (hi : c ≤ a+b+s) (bd : c ≤ d) :
    ∃ (A B C : Finset (Fin d)) (P : Finset (X d s)),
      A.card = a ∧ B.card = b ∧ C.card = c ∧ P.card = d ∧
      Disjoint (q s A 2 0) (q s C 0 1) ∧
      Disjoint (q s B 2 0) (q s C 0 1) ∧
      Disjoint (q s A 1 0) (q s B 2 0) ∧
      Disjoint P (q s A 0 2) ∧ Disjoint P (q s C 0 1) ∧ Disjoint P (q s B 2 0) := by
  obtain ⟨C,_,hc⟩ := le_card_iff_exists_subset_card.mp
    (show c ≤ (univ : Finset (Fin d)).card by simpa using bd)
  obtain ⟨A,ac,ha⟩ := le_card_iff_exists_subset_card.mp (show a ≤ C.card by omega)
  obtain ⟨B,hb,hB⟩ := le_card_iff_exists_subset_card.mp
    (show b ≤ (C \ A).card by rw [card_sdiff_of_subset ac]; omega)
  have ab : Disjoint A B := disjoint_left.mpr fun _ x y => (mem_sdiff.mp (hb y)).2 x
  have bc := hb.trans sdiff_subset
  obtain ⟨p1,p2,p3⟩ := add_edges s A B C ac bc ab
  obtain ⟨P,hP,ok⟩ := mix s A B C ac bc ab (by omega)
  exact ⟨A,B,C,P,ha,hB,hc,hP,p1,p2,p3,ok⟩

end Multicoloring.Arithmetic.Color
