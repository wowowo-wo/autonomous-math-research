import RootedBallCounts.LowerChainRecover
import RootedBallCounts.LowerChainNew
import RootedBallCounts.LowerChainDeck

/-! Inserting any positive number of cliques costs no isomorphism classes. -/

namespace RootedBallCounts
open SimpleGraph Caterpillar
open scoped Classical
variable {n R d K : ℕ}

namespace Chain
variable {A : Type}

private theorem reverse_deck {G H : SimpleGraph A} (h : SameGraphDeck R G H) :
    SameGraphDeck R H G := by
  obtain ⟨e,he⟩ := h
  refine ⟨e.symm,fun y => ?_⟩
  have h : Patch.Match R G H (e.symm y) (e (e.symm y)) := he _
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

private theorem edge_exists [Fintype A] {G : SimpleGraph A} (hd : 3 ≤ d)
    (hc : G.Connected) (hr : ∀ x, G.degree x = d) : ∃ a b, G.Adj a b := by
  obtain ⟨a⟩ := hc.nonempty
  have hp : 0 < Fintype.card (G.neighborSet a) := by
    rw [card_neighborSet_eq_degree,hr]
    omega
  obtain ⟨b,hb⟩ := Classical.choice (Fintype.card_pos_iff.mp hp)
  exact ⟨a,b,hb⟩

theorem pad (h : CleanFamily n (2*R+2) d K) (hd : 3 ≤ d) (hK : 0 < K) (k : ℕ) :
    RegularFamily (n + (k+1)*(d+1)) R d K := by
  obtain ⟨T,hc,hr,he,hi,ht⟩ := h
  let o : Fin K := ⟨0,hK⟩
  obtain ⟨a,b,hab⟩ := edge_exists hd (hc o) (hr o)
  choose u v huv hu using (fun i => edited hd (hc o) (hc i) (he o i) hab k)
  have card : Fintype.card (V (Fin n) d k) = n + (k+1)*(d+1) := by
    simp [V,Cell]
  let S i := graph (T i) (u i) (v i) d k
  let U i := (S i).overFin card
  let f (i) : S i ≃g U i := (S i).overFinIso card
  refine ⟨U,?_,?_,?_,?_⟩
  · intro i
    exact (f i).connected_iff.mp (connected hd (hc i) _ _ _)
  · intro i x
    have hdeg (z) : (S i).degree z = d := by
      cases z with
      | inl y => exact (old_degree (huv i) hd k y).trans (hr i y)
      | inr w => exact new_degree _ _ _ hd w
    exact ((f i).symm.degree_eq x).symm.trans (hdeg _)
  · intro i j
    exact (SameGraphDeck.of_iso (f i).symm).trans
      (((reverse_deck (hu i)).trans (hu j)).trans (SameGraphDeck.of_iso (f j)))
  · intro i j e
    obtain ⟨g⟩ := recover hd (ht i) (ht j) (huv i) (huv j) (((f i).trans e).trans (f j).symm)
    exact hi i j g

end Chain

theorem regular_conversion (hd : 3 ≤ d) (hK : 0 < K) (k : ℕ)
    (h : SubcubicFamily n (2*R+4) K) :
    RegularFamily (n*(2*d)+(k+1)*(d+1)) R d K :=
  Chain.pad (regularize (R := 2*R+2) h hd) hd hK k

end RootedBallCounts
