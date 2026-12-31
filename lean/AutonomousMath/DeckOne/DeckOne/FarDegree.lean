import DeckOne.FarCut

/-! Many vertices have large internal degree. A large opposite degree at
any one of them already exhibits many free pairs in a single neighborhood. -/
namespace DeckOne.Far
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {U E : Finset (Sym2 V)} {S A : Finset V} {t : ℕ}

def nbr (E : Finset (Sym2 V)) (x : V) := univ.filter fun y => s(x,y) ∈ E

@[simp] lemma mem_nbr {x y : V} : y ∈ nbr E x ↔ s(x,y) ∈ E := by simp [nbr]

lemma handshake (he : E ⊆ links V) : ∑ x, (nbr E x).card = 2 * E.card := by
  rw [← Book.degree_sum E he]
  simp only [nbr, card_filter, Book.d, Book.A]

lemma degree_bound (he : E ⊆ links V) : E.card ≤ Fintype.card V ^ 2 := by
  have h := sum_le_sum (s := univ) fun x (_ : x ∈ (univ : Finset V)) => card_le_univ (nbr E x)
  rw [handshake he, sum_const, card_univ, smul_eq_mul, ← sq] at h
  omega

def high (E : Finset (Sym2 V)) (t : ℕ) :=
  univ.filter fun x => 100000*t ≤ Fintype.card V * (nbr E x).card

lemma high_size (he : E ⊆ links V) (far : 100000*t ≤ E.card) (hn : 0 < Fintype.card V) :
    100000*t ≤ (high E t).card * Fintype.card V := by
  let n := Fintype.card V
  have hb (x : V) : n * (nbr E x).card ≤ 100000*t +
      (if 100000*t ≤ n * (nbr E x).card then n*n else 0) := by
    split
    · exact (Nat.mul_le_mul_left n (card_le_univ _)).trans (Nat.le_add_left _ _)
    omega
  have h := sum_le_sum (s := univ) (fun x _ => hb x)
  rw [← mul_sum, handshake he, sum_add_distrib, sum_const, card_univ, smul_eq_mul,
    ← sum_filter, sum_const, smul_eq_mul] at h
  change n * (2 * E.card) ≤ n * (100000*t) + (high E t).card * (n*n) at h
  rw [mul_left_comm n 2, ← mul_assoc (high E t).card, mul_comm _ n] at h
  apply Nat.le_of_mul_le_mul_left _ hn
  have hl := Nat.mul_le_mul_left n far
  change n * (100000*t) ≤ n * ((high E t).card * n)
  omega

lemma graph_subset (G : SimpleGraph V) : G.edgeFinset ⊆ links V := by
  intro e he
  exact mem_filter.mpr ⟨mem_univ _, G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp he)⟩

lemma chart_bound (G : SimpleGraph V) (hc : Cut U S t) {x : V}
    (hx : x ∈ high (internal G.edgeFinset S) t)
    (hy : Fintype.card V ≤ 400 * (nbr (G.edgeFinset \ internal G.edgeFinset S) x).card) :
    t ≤ (U.filter fun e => ∀ y ∈ e, G.Adj x y).card := by
  let I := nbr (internal G.edgeFinset S) x
  let J := nbr (G.edgeFinset \ internal G.edgeFinset S) x
  have hd (a : V) (ha : a ∈ I) (b : V) (hb : b ∈ J) : ¬ (a ∈ S ↔ b ∈ S) := by
    have hi := (mem_internal.mp (mem_nbr.mp ha)).2
    have hj := (cross_iff.mp (mem_nbr.mp hb)).2
    exact fun hab => hj (hi.trans hab)
  have hf (a : V) (ha : a ∈ I) (b : V) (hb : b ∈ J) (h : s(a,b) ∈ U) :
      s(a,b) ∈ U.filter fun e => ∀ y ∈ e, G.Adj x y := by
    refine mem_filter.mpr ⟨h, ?_⟩
    intro y he
    rcases Sym2.mem_iff.mp he with rfl | rfl
    · exact mem_edgeFinset.mp (mem_internal.mp (mem_nbr.mp ha)).1
    · exact mem_edgeFinset.mp (cross_iff.mp (mem_nbr.mp hb)).1
  have hle := hc.pairs hd hf
  have hl : 100000*t ≤ 400 * (I.card * J.card) := by
    apply (mem_filter.mp hx).2.trans
    apply (Nat.mul_le_mul_right _ hy).trans
    change 400 * J.card * I.card ≤ 400 * (I.card * J.card)
    rw [mul_assoc, mul_comm J.card]
  omega

end
end DeckOne.Far
