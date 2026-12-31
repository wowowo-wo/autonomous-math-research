import DeckOne.FarDegree

/-! If a graph has many edges internal to a near-extremal residual cut,
then either a single neighborhood contains many free pairs, or there is a
large family of free cross pairs with very few true edges. -/
namespace DeckOne
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {U : Finset (Sym2 V)} {S A : Finset V} {t : ℕ}

namespace Far

lemma rect_lower (hc : Cut U S t) (A : Finset V) :
    A.card * Fintype.card V ≤ 16 * ((rect U S A).card + 3*t) := by
  have hl {B C : Finset V} (hb : B ⊆ A) (hc' : Fintype.card V ≤ 8*C.card)
      (hd : ∀ x ∈ B, ∀ y ∈ C, ¬ (x ∈ S ↔ y ∈ S)) :
      B.card * Fintype.card V ≤ 8 * ((rect U S A).card + 3*t) := by
    apply (Nat.mul_le_mul_left _ hc').trans
    rw [mul_left_comm]
    apply Nat.mul_le_mul_left
    apply hc.pairs hd
    intro x hx y hy he
    exact mem_filter.mpr ⟨cross_iff.mpr ⟨he, hd x hx y hy⟩, x, hb hx, Sym2.mem_mk_left ..⟩
  have h1 := hl (inter_subset_left (s₁ := A) (s₂ := S)) hc.large'
    (fun x hx y hy hh => mem_compl.mp hy (hh.mp (mem_inter.mp hx).2))
  have h2 := hl (show A \ S ⊆ A from sdiff_subset) hc.large
    (fun x hx y hy hh => (mem_sdiff.mp hx).2 (hh.mpr hy))
  rw [← card_sdiff_add_card_inter A S, add_mul]
  omega

lemma rect_true (G : SimpleGraph V) (U : Finset (Sym2 V))
    (h : ∀ x ∈ A, 400 * (nbr (G.edgeFinset \ internal G.edgeFinset S) x).card < Fintype.card V) :
    400 * ((rect U S A) ∩ G.edgeFinset).card ≤ A.card * Fintype.card V := by
  let J := G.edgeFinset \ internal G.edgeFinset S
  let F := fun x => (nbr J x).map (Sym2.mkEmbedding x)
  have hs : rect U S A ∩ G.edgeFinset ⊆ A.biUnion F := by
    intro e he
    obtain ⟨hr, hg⟩ := mem_inter.mp he
    obtain ⟨hc, x, hx, hxe⟩ := mem_filter.mp hr
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hxe
    have hj : s(x,y) ∈ J := cross_iff.mpr ⟨hg, (cross_iff.mp hc).2⟩
    exact mem_biUnion.mpr ⟨x, hx, mem_map.mpr ⟨y, mem_nbr.mpr hj, rfl⟩⟩
  apply (Nat.mul_le_mul_left _ ((card_le_card hs).trans card_biUnion_le)).trans
  rw [mul_sum]
  calc
    _ ≤ ∑ _x ∈ A, Fintype.card V := by
      apply sum_le_sum
      intro x hx
      unfold F
      rw [card_map]
      exact (h x hx).le
    _ = _ := by simp

end Far

open Far in
theorem far_alternative (G : SimpleGraph V) (hu : U ⊆ links V)
    (hs : (internal U S).card * 2 + 4*U.card ≤ Fintype.card V ^ 2)
    (near : Fintype.card V ^ 2 / 4 < U.card+t)
    (far : 100000*t ≤ (internal G.edgeFinset S).card) :
    (∃ x : V, t ≤ (U.filter fun e => ∀ y ∈ e, G.Adj x y).card) ∨
      ∃ A : Finset V, 4*t ≤ (rect U S A).card ∧
        8*((rect U S A) ∩ G.edgeFinset).card ≤ (rect U S A).card := by
  have he := (internal_subset G.edgeFinset S).trans (graph_subset G)
  have ht := far.trans (degree_bound he)
  have hc := cut hu hs near ht
  have hn : 0 < Fintype.card V := by
    have hp := hc.pos
    by_contra! h
    rw [show Fintype.card V = 0 by omega, zero_pow (by decide : (2 : ℕ) ≠ 0)] at ht
    omega
  let A := high (internal G.edgeFinset S) t
  by_cases hx : ∃ x ∈ A,
      Fintype.card V ≤ 400 * (nbr (G.edgeFinset \ internal G.edgeFinset S) x).card
  · obtain ⟨x, h1, h2⟩ := hx
    exact Or.inl ⟨x, chart_bound G hc h1 h2⟩
  push Not at hx
  have ha : 100000*t ≤ A.card * Fintype.card V := high_size he far hn
  have hl := rect_lower hc A
  have hb := rect_true G U hx
  exact Or.inr ⟨A, by omega, by omega⟩

end
end DeckOne
