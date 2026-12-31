import DeckOne.BuildGraph

namespace DeckOne.Build
open Finset SimpleGraph Sum
open scoped Classical
noncomputable section

variable {m r k : ℕ}

def star (d : ℕ) : RootCard where
  Vertex := Fin (d+1)
  graph := fromRel (fun x _ => x = (0 : Fin (d+1)))
  root := 0

lemma independent {B : Board m} {x y z : Vert m r}
    (hy : (graph r B).Adj x y) (hz : (graph r B).Adj x z) :
    ¬ (graph r B).Adj y z := by
  cases x <;> cases y <;> cases z <;> simp_all [graph, adj]

lemma star_adj (B : Board m) (x : Vert m r) (y z : ballOne (graph r B) x) :
    (graph r B).Adj y z ↔ y ≠ z ∧ (y.val = x ∨ z.val = x) := by
  have hy : y.val = x ∨ (graph r B).Adj x y := y.property
  have hz : z.val = x ∨ (graph r B).Adj x z := z.property
  constructor
  · intro h
    refine ⟨fun e => h.ne (congrArg Subtype.val e), ?_⟩
    rcases hy with e|a
    · exact Or.inl e
    rcases hz with e|b
    · exact Or.inr e
    exact (independent a b h).elim
  rintro ⟨hne,e|e⟩
  · rw [e]
    exact hz.resolve_left fun ez => hne (Subtype.ext (e.trans ez.symm))
  · rw [e]
    exact (hy.resolve_left fun ey => hne (Subtype.ext (ey.trans e.symm))).symm

lemma fits_star (B : Board m) (x : Vert m r) :
    Fits (graph r B) x (star ((graph r B).degree x)) := by
  let G := graph r B
  let o : ballOne G x := ⟨x,Set.mem_insert _ _⟩
  have hc : Fintype.card (ballOne G x) = Fintype.card (Fin (G.degree x + 1)) := by
    rw [Fintype.card_fin, Set.fintypeCard_eq_ncard, ballOne,
      Set.ncard_insert_of_notMem G.notMem_neighborSet_self, G.ncard_neighborSet]
  let f := Fintype.equivOfCardEq hc
  let e := f.trans (Equiv.swap (f o) 0)
  have he : e o = 0 := Equiv.swap_apply_left _ _
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }, he⟩
  intro y z
  change (fromRel (fun a _ => a = (0 : Fin (G.degree x + 1)))).Adj (e y) (e z) ↔
    (graph r B).Adj y z
  rw [fromRel_adj, star_adj, ← he]
  simp only [ne_eq, e.injective.eq_iff, Subtype.ext_iff, o]

end
end DeckOne.Build
