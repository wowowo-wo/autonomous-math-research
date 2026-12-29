import IntervalLink.Move

/-!
# Counting moves

A word, a stage, and a column give a move by folding the key and the
offset at that stage into their lower halves and clearing one bit.
Recording the three overwritten bits suffices to reverse this operation.
-/
namespace IntervalLink.Word
open Finset

variable {L d M : ℕ}

/-- The number of words before imposing any restrictions on moves. -/
theorem card (L d M : ℕ) :
    Fintype.card (Word L d M) = (4*d*M)^L * 2^(2*d) := by
  let e : Word L d M ≃ (Fin L → Fin (2*d)) × (Fin L → Fin (2*M)) × (Fin (2*d) → Fin 2) :=
    ⟨fun x => (x.key, x.off, x.bit), fun z => ⟨z.1, z.2.1, z.2.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.card_congr e]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  rw [← Nat.mul_assoc, ← Nat.mul_pow, show 2*d * (2*M) = 4*d*M by ring]

private theorem half {n : ℕ} (u : Fin (2*n)) :
    ∃ x : Fin (2*n), ∃ flag : Bool, x.val < n ∧
      u.val = x.val + if flag then n else 0 := by
  by_cases h : u.val < n
  · exact ⟨u, false, h, by simp⟩
  exact ⟨⟨u.val - n, by omega⟩, true, by simp; omega, by simp; omega⟩

private theorem update_half {n : ℕ} (u : Fin L → Fin (2*n)) (l : Fin L) :
    ∃ x : Fin L → Fin (2*n), ∃ flag : Bool, (x l).val < n ∧
      ∀ i, (u i).val = (x i).val + if i = l then (if flag then n else 0) else 0 := by
  obtain ⟨v, b, hv, eb⟩ := half (u l)
  refine ⟨Function.update u l v, b, by simpa, fun i => ?_⟩
  by_cases h : i = l
  · simpa [h] using eb
  simp [h]

private abbrev Record (L d M : ℕ) :=
  (Word L d M × Word L d M) × Bool × Bool × Fin 2

private structure Encodes (a : Fin (2*d) → ℕ) (w : Word L d M) (l : Fin L) (j : Fin d)
    (e : Record L d M) (s : Fin (2*d)) : Prop where
  step : Diff a e.1.1 e.1.2 (unitStep l s)
  col : (e.1.2.key l).val = d + j.val
  key : ∀ i, (w.key i).val = (e.1.1.key i).val +
    if i = l then (if e.2.1 then d else 0) else 0
  off : ∀ i, (w.off i).val = (e.1.1.off i).val +
    if i = l then (if e.2.2.1 then M else 0) else 0
  bit : ∀ t, w.bit t = if t = s then e.2.2.2 else e.1.1.bit t

variable {a : Fin (2*d) → ℕ}

private theorem make_record (ha : ∀ s, 1 ≤ a s ∧ a s ≤ M)
    (w : Word L d M) (l : Fin L) (j : Fin d) :
    ∃ e : Record L d M, ∃ s, Encodes a w l j e s := by
  obtain ⟨key, k, hk, ek⟩ := update_half w.key l
  obtain ⟨off, o, ho, eo⟩ := update_half w.off l
  let col : Fin (2*d) := ⟨d+j.val, by omega⟩
  let s : Fin (2*d) := ⟨col.val - (key l).val - 1, by omega⟩
  let v : Fin (2*M) := ⟨(off l).val + a s, by have := (ha s).2; omega⟩
  let x : Word L d M := ⟨key, off, Function.update w.bit s 0⟩
  let y : Word L d M :=
    ⟨Function.update key l col, Function.update off l v, Function.update w.bit s 1⟩
  have step : Diff a x y (unitStep l s) := by
    constructor
    · intro i
      by_cases hi : i = l
      · simp [hi, side, x, y, col, hk, unitStep]
      simp [hi, side, x, y, unitStep]
    · intro i
      by_cases hi : i = l
      · simp [hi, x, y, unitStep, ite_mul, s, col]
        omega
      simp [hi, x, y, unitStep]
    · intro i
      by_cases hi : i = l
      · simp [hi, x, y, unitStep, ite_mul, v]
      simp [hi, x, y, unitStep]
    · intro t
      by_cases ht : t = s
      · simp [ht, x, y, unitStep]
      simp [ht, x, y, unitStep]
  refine ⟨((x,y), k, o, w.bit s), s, step, ?_, ek, eo, ?_⟩
  · simp [y, col]
  intro t
  by_cases h : t = s <;> simp [h, x]

/-- The nonzero key change identifies the stage and then the bit.
The terminal key gives the column. -/
private theorem same_record {w w' : Word L d M} {l l' : Fin L} {j j' : Fin d}
    {e : Record L d M} {s s' : Fin (2*d)}
    (h : Encodes a w l j e s) (h' : Encodes a w' l' j' e s') :
    (w,l,j) = (w',l',j') := by
  have diff := (h.step.key l).symm.trans (h'.step.key l)
  have el : l = l' := by
    by_contra ne
    simp [unitStep, ne, ite_mul] at diff
    omega
  subst l'
  have es : s = s' := by
    simp [unitStep, ite_mul] at diff
    omega
  subst s'
  have ej : j = j' := by
    have := h.col.symm.trans h'.col
    omega
  have ew : w = w' :=
    ext (fun i => Fin.ext ((h.key i).trans (h'.key i).symm))
      (fun i => Fin.ext ((h.off i).trans (h'.off i).symm))
      (fun t => (h.bit t).trans (h'.bit t).symm)
  rw [ew, ej]

/-- A set containing each move in its given orientation. -/
theorem tally_oriented (a : Fin (2*d) → ℕ) (ha : ∀ s, 1 ≤ a s ∧ a s ≤ M)
    (E : Finset (Word L d M × Word L d M))
    (hE : ∀ x y, Move a x y → (x,y) ∈ E) :
    Fintype.card (Word L d M) * L * d ≤ 8 * E.card := by
  classical
  let F : Word L d M × Fin L × Fin d → Record L d M :=
    fun p => (make_record ha p.1 p.2.1 p.2.2).choose
  have spec (w : Word L d M) (l : Fin L) (j : Fin d) :
      ∃ s, Encodes a w l j (F (w,l,j)) s :=
    (make_record ha w l j).choose_spec
  have inj : Function.Injective F := by
    rintro ⟨w,l,j⟩ ⟨w',l',j'⟩ eq
    obtain ⟨s, hs⟩ := spec w l j
    obtain ⟨s', hs'⟩ := spec w' l' j'
    rw [eq] at hs
    exact same_record hs hs'
  have maps : Set.MapsTo F (↑(univ : Finset (Word L d M × Fin L × Fin d)))
      (↑(E ×ˢ (univ : Finset (Bool × Bool × Fin 2)))) := by
    rintro ⟨w,l,j⟩ _
    obtain ⟨s, hs⟩ := spec w l j
    exact mem_product.mpr ⟨hE _ _ ⟨l, s, hs.step⟩, mem_univ _⟩
  have h := card_le_card_of_injOn F maps inj.injOn
  simp only [card_product, card_univ, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin] at h
  rw [Nat.mul_assoc, Nat.mul_comm 8]
  exact h

/-- Doubling the stored set accounts for arbitrary edge orientations. -/
theorem tally (a : Fin (2*d) → ℕ) (ha : ∀ s, 1 ≤ a s ∧ a s ≤ M)
    (E : Finset (Word L d M × Word L d M))
    (hE : ∀ x y, Move a x y → (x,y) ∈ E ∨ (y,x) ∈ E) :
    Fintype.card (Word L d M) * L * d ≤ 16 * E.card := by
  let S := E ∪ E.image Prod.swap
  have hs : S.card ≤ E.card + E.card :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  have h := tally_oriented a ha S (by
    intro x y h
    rcases hE x y h with e|e
    · exact mem_union_left _ e
    exact mem_union_right _ (mem_image_of_mem Prod.swap e))
  omega

end IntervalLink.Word
