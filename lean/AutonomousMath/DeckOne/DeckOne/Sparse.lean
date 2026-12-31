import DeckOne.Upper
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi

/-! A complementary sparse count by charging the cost of automorphisms. -/

namespace DeckOne
open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [Fintype I] {G H : SimpleGraph V}

omit [Fintype V] in
private theorem parent_exists (c : G.Connected) (r x : V) :
    ∃ y, x ≠ r → G.Adj y x ∧ G.dist y r < G.dist x r := by
  obtain ⟨p,hp⟩ := (c.preconnected x r).exists_walk_length_eq_dist
  cases p with
  | nil => exact ⟨r,fun h => (h rfl).elim⟩
  | cons h p =>
    refine ⟨_,fun _ => ⟨h.symm,?_⟩⟩
    rw [← hp,Walk.length_cons]
    exact Nat.lt_succ_of_le (dist_le p)

private def number (d : ℕ) (H : SimpleGraph V) (a : V) (h : H.degree a ≤ d) :
    H.neighborSet a ↪ Fin d :=
  (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin,card_neighborSet_eq_degree]; exact h)).some

private def position (d : ℕ) (H : SimpleGraph V) (a b : V) : Option (Fin d) :=
  if h : H.degree a ≤ d ∧ H.Adj a b then some (number d H a h.1 ⟨b,h.2⟩) else none

private theorem resolve {a b c : V} {d : ℕ} (deg : H.degree a ≤ d)
    (hb : H.Adj a b) (hc : H.Adj a c)
    (h : position d H a b = position d H a c) : b = c := by
  simp only [position,dite_eq_left (And.intro deg hb),dite_eq_left (And.intro deg hc),
    Option.some.injEq] at h
  exact congrArg Subtype.val ((number d H a deg).injective h)

private def trace (c : G.Connected) (d : ℕ) (r : V) (e : G ≃g H) : V → Option (Fin d) :=
  fun x => position d H (e (parent_exists c r x).choose) (e x)

private theorem trace_unique (c : G.Connected) (d : ℕ) (r : V) (deg : ∀ x, G.degree x ≤ d)
    (e f : G ≃g H) (eq : e r = f r) (tr : trace c d r e = trace c d r f) :
    ∀ x, e x = f x := by
  intro x
  generalize h : G.dist x r = k
  induction k using Nat.strong_induction_on generalizing x with
  | ind k ih =>
    by_cases same : x = r
    · exact same ▸ eq
    let p := (parent_exists c r x).choose
    obtain ⟨adj,lt⟩ := (parent_exists c r x).choose_spec same
    have prev : e p = f p := ih _ (lt.trans_eq h) p rfl
    have indexed := congrFun tr x
    change position d H (e p) (e x) = position d H (f p) (f x) at indexed
    rw [prev] at indexed
    apply resolve ((f.degree_eq p).trans_le (deg p)) _ (f.map_adj_iff.mpr adj) indexed
    rw [← prev]
    exact e.map_adj_iff.mpr adj

private theorem permutation_unique (c : G.Connected) (d : ℕ) (r : V)
    (deg : ∀ x, G.degree x ≤ d) (e f : Equiv.Perm V)
    (he : G.map e = G.map f) (eq : e r = f r)
    (tr : trace c d r (Iso.map e G) = trace c d r (Iso.map f G)) : e = f := by
  have g : ∀ (H K : SimpleGraph V) (u : G ≃g H) (v : G ≃g K), H = K →
      u r = v r → trace c d r u = trace c d r v → ∀ x, u x = v x := by
    rintro H K u v rfl
    exact trace_unique c d r deg u v
  exact Equiv.ext (g _ _ (Iso.map e G) (Iso.map f G) he eq tr)

/-- This estimate needs no deck data. Labeling and the cost of possible
automorphisms are both included, even for bounded d. -/
theorem sparse_count (G : I → SimpleGraph V) (c : ∀ i, (G i).Connected)
    (d : ℕ) (deg : ∀ i x, (G i).degree x ≤ d)
    (inj : ∀ i j, Nonempty (G i ≃g G j) → i = j) (r : V) :
    Fintype.card I * (Fintype.card V).factorial ≤
      choices ((Fintype.card V).choose 2) (Fintype.card V*d/2) *
      (Fintype.card V * (d+1)^Fintype.card V) := by
  let n := Fintype.card V
  let U := (range (n*d/2+1)).biUnion fun j => powersetCard j (links V)
  let label (p : I × Equiv.Perm V) := ((G p.1).map p.2).edgeFinset
  let pack (p : I × Equiv.Perm V) :=
    (label p, p.2 r, trace (c p.1) d r (Iso.map p.2 (G p.1)))
  have valid (p : I × Equiv.Perm V) : label p ∈ U := by
    have m : (label p).card ≤ n*d/2 :=
      (Iso.map p.2 (G p.1)).card_edgeFinset_eq.symm.trans_le (edge_limit _ d (deg p.1))
    refine mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le m),mem_powersetCard.mpr ⟨?_,rfl⟩⟩
    exact fun e he => mem_filter.mpr ⟨mem_univ _,
      ((G p.1).map p.2).not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp he)⟩
  have uniq : Function.Injective pack := by
    rintro ⟨i,e⟩ ⟨j,f⟩ h
    obtain ⟨a,b⟩ := Prod.mk.inj h
    have eq : (G i).map e = (G j).map f := by
      apply edgeSet_injective
      ext x
      simpa [label] using Finset.ext_iff.mp a x
    have hj : i = j := by
      apply inj
      refine ⟨(Iso.map e (G i)).trans ?_⟩
      rw [eq]
      exact (Iso.map f (G j)).symm
    subst j
    obtain ⟨q,w⟩ := Prod.mk.inj b
    exact congrArg (Prod.mk i) (permutation_unique (c i) d r (deg i) e f eq q w)
  have cnt : (univ : Finset (I × Equiv.Perm V)).card ≤
      (U ×ˢ (univ : Finset (V × (V → Option (Fin d))))).card :=
    card_le_card_of_injOn pack (fun p _ => mem_product.mpr ⟨valid p,mem_univ _⟩) uniq.injOn
  simp only [card_product,card_univ,Fintype.card_prod,Fintype.card_perm,Fintype.card_fun,
    Fintype.card_option,Fintype.card_fin] at cnt
  apply cnt.trans
  refine Nat.mul_le_mul_right _ (card_biUnion_le.trans ?_)
  exact sum_le_sum fun j _ => by rw [card_powersetCard,links_size]

end
end DeckOne
