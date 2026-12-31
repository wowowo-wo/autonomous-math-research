import RootedBallCounts.LowerGraph
import RootedBallCounts.LowerGrowth

/-! A finite, uniform lower bound with a common labeled vertex set. -/

namespace RootedBallCounts.Caterpillar

open SimpleGraph
open scoped Classical

variable {A B C : Type} {G : SimpleGraph A} {H : SimpleGraph B} {J : SimpleGraph C}
variable {R n : ℕ}

theorem SameGraphDeck.trans (a : SameGraphDeck R G H) (b : SameGraphDeck R H J) :
    SameGraphDeck R G J := by
  obtain ⟨e,he⟩ := a
  obtain ⟨f,hf⟩ := b
  refine ⟨e.trans f, fun x => ?_⟩
  obtain ⟨a,ha⟩ := he x
  obtain ⟨b,hb⟩ := hf (e x)
  exact ⟨a.trans b, (congrArg b ha).trans hb⟩

theorem SameGraphDeck.of_iso (e : G ≃g H) : SameGraphDeck R G H := by
  refine ⟨e.toEquiv,fun x => ?_⟩
  have h : Set.BijOn e {a | G.dist x a ≤ R} {b | H.dist (e x) b ≤ R} := by
    refine ⟨?_, e.injective.injOn, ?_⟩
    · intro a ha
      change H.dist (e x) (e a) ≤ R
      rw [e.dist_eq]
      exact ha
    · intro b hb
      obtain ⟨a,rfl⟩ := e.surjective b
      change H.dist (e x) (e a) ≤ R at hb
      exact ⟨a, by rw [e.dist_eq] at hb; exact hb, rfl⟩
  exact ⟨e.induce h,rfl⟩

/-- There are at least K pairwise nonisomorphic subcubic trees on n vertices
giving the same induced rooted radius-R deck, where
16(9R + floor(log₂ n) + 3) log K ≥ n log n. -/
theorem uniform_tree_lower (hn : 2^20 ≤ n) (hr : 1 ≤ R) (hR : 32*R ≤ n) :
    ∃ (K : ℕ) (T : Fin K → SimpleGraph (Fin n)),
      n^n ≤ K^(16 * (9*R + Nat.log 2 n + 3)) ∧
      (∀ i, (T i).IsTree) ∧
      (∀ i x, (T i).degree x ≤ 3) ∧
      (∃ i, ∀ j, SameGraphDeck R (T i) (T j)) ∧
      (∀ i j, (T i ≃g T j) → i = j) := by
  obtain ⟨m,p,hm,hb,hp,hp',he⟩ := parameters hn hR
  obtain ⟨L,w,hc,ht,hd,hd',hi,hk⟩ := subcubic_tree_family hm hr hb hp
  let K := Fintype.card (Layout m R)
  let idx : Layout m R ≃ Fin K := Fintype.equivFin _
  have card (a) : Fintype.card (Vertex (w a)) = n := by
    rw [← Nat.card_eq_fintype_card, hc a]
  let T (i : Fin K) := (graph (w (idx.symm i))).overFin (card _)
  let iso (i : Fin K) : graph (w (idx.symm i)) ≃g T i :=
    (graph (w (idx.symm i))).overFinIso (card _)
  refine ⟨K,T,?_,fun i => (iso i).isTree_iff.mp (ht _),?_,?_,?_⟩
  · have hw : 9*R + Nat.log 2 n + 3 = width R p := by unfold width; omega
    rw [hw]
    unfold K
    rw [hk]
    exact he
  · intro i x
    have heq := (iso i).symm.degree_eq x
    exact heq ▸ hd _ ((iso i).symm x)
  · let i := idx (initial m R)
    refine ⟨i,fun j => ?_⟩
    apply SameGraphDeck.trans (SameGraphDeck.of_iso (iso i).symm)
    refine SameGraphDeck.trans ?_ (SameGraphDeck.of_iso (iso j))
    rw [show idx.symm i = initial m R by exact idx.symm_apply_apply _]
    exact hd' _
  · intro i j e
    exact idx.symm.injective (hi _ _ (((iso i).trans e).trans (iso j).symm))

end RootedBallCounts.Caterpillar
