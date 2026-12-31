import RootedBallCounts.LowerRecovery
import Mathlib.Data.Fintype.Sum

/-! A prescribed order and an exact lower bound on the size of a single deck fiber. -/

namespace RootedBallCounts.Caterpillar

open scoped Classical

variable {m p R L n : ℕ}

private def join (w : Fin L → Prop) : Fin L ⊕ {i // w i} → Vertex w
  | .inl i => base w i
  | .inr i => ⟨(i.val,1),fun _ => i.property⟩

private theorem join_bijective (w : Fin L → Prop) : Function.Bijective (join w) := by
  constructor
  · rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (congrArg pos h)
    · have : (0 : ℕ) = 1 := congrArg ht h
      contradiction
    · have : (1 : ℕ) = 0 := congrArg ht h
      contradiction
    · exact congrArg Sum.inr (Subtype.ext (congrArg pos h))
  · intro x
    by_cases hh : ht x = 0
    · exact ⟨Sum.inl (pos x), ext_vertex rfl hh.symm⟩
    · have hh' : ht x = 1 := by have := ht_le x; omega
      exact ⟨Sum.inr ⟨pos x, x.property hh'⟩,ext_vertex rfl hh'.symm⟩

theorem order_formula (w : Fin L → Prop) :
    Fintype.card (Vertex w) = L + Fintype.card {i // w i} := by
  rw [← Fintype.card_congr (Equiv.ofBijective _ (join_bijective w)),
    Fintype.card_sum, Fintype.card_fin]

noncomputable def ones (words : Fin m → Fin p → Bool) (a : Layout m R) :=
  Fintype.card {i // spine (m * width R p) words a i}

theorem ones_le (words : Fin m → Fin p → Bool) (a : Layout m R) :
    ones words a ≤ m * width R p - 4*R := by
  let f : {i // spine (m * width R p) words a i} → Fin (m * width R p - 4*R) :=
    fun i => ⟨i.val.val, by have := mark_bounds words a i.property; omega⟩
  have hf : Function.Injective f :=
    fun _ _ h => Subtype.ext (Fin.ext (congrArg (@Fin.val (m * width R p - 4*R)) h))
  simpa [ones] using Fintype.card_le_of_injective f hf

theorem order_padded (hl : m * width R p ≤ L) (words : Fin m → Fin p → Bool)
    (a : Layout m R) : Fintype.card (Vertex (spine L words a)) = L + ones words a := by
  let e : {i // spine L words a i} ≃ {i // spine (m * width R p) words a i} :=
    { toFun := fun i => ⟨⟨i.val.val, by have := mark_bounds words a i.property; omega⟩, i.property⟩
      invFun := fun i => ⟨⟨i.val.val, by omega⟩, i.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [order_formula, Fintype.card_congr e]
  rfl

def initial (m R : ℕ) : Layout m R := (Equiv.refl _, fun _ => 0)

/-- An indexed family of caterpillar metrics of order n, pairwise nonisometric,
with a single common deck. The root matchings need not be global isometries. -/
theorem caterpillar_family (hm : 1 ≤ m) (hr : 1 ≤ R) (hn : 2*(m * width R p) ≤ n)
    (hp : m ≤ 2^p) :
    ∃ (L : ℕ) (w : Layout m R → Fin L → Prop),
      (∀ a, Fintype.card (Vertex (w a)) = n) ∧
      (∀ a, SameDeck R (w (initial m R)) (w a)) ∧
      (∀ a b, Isometric (w a) (w b) → a = b) ∧
      Fintype.card (Layout m R) = m.factorial * (R+1)^m := by
  obtain ⟨words⟩ : Nonempty (Fin m ↪ (Fin p → Bool)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hp)
  let t := ones words (initial m R)
  let L := n - t
  have ht : t ≤ m * width R p - 4*R := ones_le _ _
  have hw : width R p ≤ m * width R p := by
    simpa using Nat.mul_le_mul_right (width R p) hm
  have hb : 9*R+p+2 ≤ m * width R p := hw
  have hl : m * width R p + 4*R ≤ L := by unfold L; omega
  have hl' : m * width R p ≤ L := by omega
  refine ⟨L,spine L words,?_,common_deck hl' words,?_,layout_card _ _⟩
  · intro a
    obtain ⟨e,_⟩ := common_deck hl' words a
    rw [← Fintype.card_congr e, order_padded hl']
    change L + t = n
    unfold L
    omega
  · intro a b h
    exact layouts_distinct hm hr hl words.injective h

end RootedBallCounts.Caterpillar
