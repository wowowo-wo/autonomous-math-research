import RootedBallCounts.LowerCount
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.SetTheory.Cardinal.NatCard

/-! The metric model is the graph metric of an unweighted simple subcubic tree.
Its centered metric ball bijections identify the induced rooted subgraphs. -/

namespace RootedBallCounts.Caterpillar

open SimpleGraph
open scoped Classical

variable {L R : ℕ} {w v : Fin L → Prop}

def graph (w : Fin L → Prop) : SimpleGraph (Vertex w) where
  Adj x y := d x y = 1
  symm := ⟨fun x y h => (symm_d y x).trans h⟩
  loopless := ⟨fun x h => Nat.zero_ne_one ((self_d x).symm.trans h)⟩

private theorem step {x y : Vertex w} (h : x ≠ y) :
    ∃ z, (graph w).Adj x z ∧ d z y + 1 = d x y := by
  have hd : d x y = (pos x).val - (pos y).val + ((pos y).val - (pos x).val)
      + ht x + ht y := by rw [d, ite_eq_right h]
  have hx := ht_le x
  have hy := ht_le y
  by_cases h₁ : ht x = 1
  · refine ⟨base w (pos x), ?_, ?_⟩
    · change d _ _ = 1
      rw [symm_d, d_base]
      omega
    · rw [d_base]
      omega
  rcases lt_trichotomy (pos x).val (pos y).val with h₂|h₂|h₂
  · refine ⟨base w ⟨(pos x).val + 1,by omega⟩, ?_, ?_⟩
    · change d _ _ = 1
      rw [symm_d, d_base]
      simp only
      omega
    · rw [d_base]
      simp only
      omega
  · have hh : ht x ≠ ht y := fun e => h (ext_vertex (Fin.ext h₂) e)
    exact ⟨y, show d x y = 1 by omega, by rw [self_d]; omega⟩
  · refine ⟨base w ⟨(pos x).val - 1,by omega⟩, ?_, ?_⟩
    · change d _ _ = 1
      rw [symm_d, d_base]
      simp only
      omega
    · rw [d_base]
      simp only
      omega

theorem shortest (x y : Vertex w) : ∃ P : (graph w).Walk x y, P.length = d x y := by
  suffices ∀ n x, d x y = n → ∃ P : (graph w).Walk x y, P.length = d x y from this _ x rfl
  intro n
  induction n with
  | zero =>
    intro a ha
    by_cases e : a = y
    · subst a
      exact ⟨.nil, by simp⟩
    obtain ⟨z,_,hz⟩ := step e
    omega
  | succ n ih =>
    intro a ha
    have hn : a ≠ y := by intro e; subst a; rw [self_d] at ha; omega
    obtain ⟨z,hz,hz'⟩ := step hn
    obtain ⟨p,hp⟩ := ih z (by omega)
    exact ⟨.cons hz p, by rw [Walk.length_cons, hp, hz']⟩

theorem graph_connected (w : Fin L → Prop) (hL : 0 < L) : (graph w).Connected := by
  have : Nonempty (Vertex w) := ⟨leftEnd w hL⟩
  exact ⟨fun x y => ⟨(shortest x y).choose⟩⟩

theorem walk_bound {x y : Vertex w} (p : (graph w).Walk x y) : d x y ≤ p.length := by
  induction p with
  | nil => simp
  | @cons x z y h p ih =>
    have hd : d x z = 1 := h
    have ht := tri_d x z y
    rw [Walk.length_cons]
    omega

theorem graph_distance (x y : Vertex w) : (graph w).dist x y = d x y := by
  obtain ⟨p,hp⟩ := shortest x y
  have hr : (graph w).Reachable x y := ⟨p⟩
  obtain ⟨q,hq⟩ := hr.exists_walk_length_eq_dist
  exact le_antisymm (hp ▸ dist_le p) (hq ▸ walk_bound q)


theorem subcubic (x : Vertex w) : (graph w).degree x ≤ 3 := by
  rw [← card_neighborSet_eq_degree]
  let idn : (graph w).neighborSet x → Fin 3 := fun y =>
    ⟨(pos y.val).val + 1 - (pos x).val, by
      have h : d x y.val = 1 := y.property
      have := coord_bound x y.val
      omega⟩
  have inj : Function.Injective idn := by
    intro y z e
    replace e := congrArg Fin.val e
    unfold idn at e
    simp only at e
    have h₁ : d x y.val = 1 := y.property
    have h₂ : d x z.val = 1 := z.property
    unfold d at h₁ h₂
    split at h₁ <;> try contradiction
    split at h₂ <;> try contradiction
    exact Subtype.ext (ext_vertex (Fin.ext (by omega)) (by omega))
  simpa using Fintype.card_le_of_injective idn inj

private def key (x : Vertex w) := (pos x).val + ht x

private theorem orient (e : (graph w).edgeSet) :
    ∃ x y : Vertex w, e.val = s(x,y) ∧ d x y = 1 ∧ key y < key x := by
  obtain ⟨u,hu⟩ := e
  induction u using Sym2.inductionOn with
  | _ x y =>
    have hd : d x y = 1 := ((graph w).mem_edgeSet).mp hu
    have hn : key x ≠ key y := by
      unfold key
      unfold d at hd
      split at hd <;> omega
    rcases lt_or_gt_of_ne hn with h|h
    · exact ⟨y,x,Sym2.eq_swap, (symm_d _ _).trans hd, h⟩
    · exact ⟨x,y,rfl,hd,h⟩

private theorem predecessor {x y z : Vertex w}
    (hy : d x y = 1) (hz : d x z = 1) (h₁ : key y < key x) (h₂ : key z < key x) :
    y = z := by
  unfold key at h₁ h₂
  unfold d at hy hz
  split at hy <;> try contradiction
  split at hz <;> try contradiction
  exact ext_vertex (Fin.ext (by omega)) (by omega)

theorem tree (w : Fin L → Prop) (hL : 0 < L) : (graph w).IsTree := by
  have hc := graph_connected w hL
  refine isTree_iff_connected_and_card.mpr ⟨hc, Nat.le_antisymm ?_
    hc.card_vert_le_card_edgeSet_add_one⟩
  choose x y he hd hk using (orient (w := w))
  have hx : Function.Injective x := by
    intro a b hab
    have hd' := hd a
    have hk' := hk a
    rw [hab] at hd' hk'
    have hy := predecessor hd' (hd b) hk' (hk b)
    exact Subtype.ext (by rw [he a, he b, hab, hy])
  have hn (a) : x a ≠ leftEnd w hL := by
    intro e
    have h := hk a
    rw [e] at h
    exact Nat.not_lt_zero _ h
  let f : Option (graph w).edgeSet → Vertex w := fun o => o.elim (leftEnd w hL) x
  have hf : Function.Injective f := by
    rintro (_|a) (_|b) e
    · rfl
    · exact (hn b e.symm).elim
    · exact (hn a e).elim
    · exact congrArg some (hx e)
  simpa only [Finite.card_option] using Nat.card_le_card_of_injective f hf


variable {A B : Type}

/-- Match roots bijectively, with a separate rooted isomorphism of induced
radius-R balls for every matched pair. Used only for connected graphs. -/
def SameGraphDeck (R : ℕ) (G : SimpleGraph A) (H : SimpleGraph B) : Prop :=
  ∃ e : A ≃ B, ∀ x, ∃ f :
    G.induce {y | G.dist x y ≤ R} ≃g H.induce {z | H.dist (e x) z ≤ R},
    f ⟨x, show G.dist x x ≤ R by simp⟩ =
      ⟨e x, show H.dist (e x) (e x) ≤ R by simp⟩

private def toBall (R : ℕ) (x : Vertex w) :
    {a // (graph w).dist x a ≤ R} ≃ Ball R x where
  toFun := fun a => ⟨a.val, by rw [← graph_distance]; exact a.property⟩
  invFun := fun a => ⟨a.val, by rw [graph_distance]; exact a.property⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private theorem graph_ball {x : Vertex w} {y : Vertex v} (h : SameBall R x y) :
    ∃ f : (graph w).induce {a | (graph w).dist x a ≤ R} ≃g
          (graph v).induce {b | (graph v).dist y b ≤ R},
      f ⟨x, show (graph w).dist x x ≤ R by simp⟩ =
        ⟨y, show (graph v).dist y y ≤ R by simp⟩ := by
  obtain ⟨e,hr,hd⟩ := h
  let f := ((toBall R x).trans e).trans (toBall R y).symm
  refine ⟨⟨f,?_⟩,?_⟩
  · intro a b
    change d (e (toBall R x a)).val (e (toBall R x b)).val = 1 ↔ d a.val b.val = 1
    rw [hd]
    rfl
  · apply Subtype.ext
    have hv := congrArg (fun b : Ball R y => b.val) hr
    exact hv

theorem graph_deck (h : SameDeck R w v) : SameGraphDeck R (graph w) (graph v) := by
  obtain ⟨e,he⟩ := h
  exact ⟨e,fun x => graph_ball (he x)⟩

theorem iso_metric (e : graph w ≃g graph v) : Isometric w v := by
  refine ⟨e.toEquiv,fun x y => ?_⟩
  have h := e.dist_eq x y
  rw [graph_distance, graph_distance] at h
  exact h

/-- An explicit factorial-power lower bound in the class of unweighted
trees of maximum degree three, with exactly the requested order. -/
theorem subcubic_tree_family {m p n : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ R)
    (hn : 2*(m * width R p) ≤ n) (hp : m ≤ 2^p) :
    ∃ (L : ℕ) (w : Layout m R → Fin L → Prop),
      (∀ a, Nat.card (Vertex (w a)) = n) ∧
      (∀ a, (graph (w a)).IsTree) ∧
      (∀ a x, (graph (w a)).degree x ≤ 3) ∧
      (∀ a, SameGraphDeck R (graph (w (initial m R))) (graph (w a))) ∧
      (∀ a b, (graph (w a) ≃g graph (w b)) → a = b) ∧
      Fintype.card (Layout m R) = m.factorial * (R+1)^m := by
  obtain ⟨L,w,hn',hd,hi,hc⟩ := caterpillar_family hm hr hn hp
  have hL : 0 < L := by
    have hw : width R p ≤ m * width R p := by
      simpa using Nat.mul_le_mul_right (width R p) hm
    have hb : 9*R+p+2 ≤ m * width R p := hw
    have hc' := hn' (initial m R)
    by_contra h
    have : IsEmpty (Vertex (w (initial m R))) :=
      ⟨fun x => by have := (pos x).isLt; omega⟩
    rw [Fintype.card_eq_zero] at hc'
    omega
  exact ⟨L,w,fun a => by rw [Nat.card_eq_fintype_card, hn' a],
    fun a => tree _ hL, fun _ x => subcubic x, fun a => graph_deck (hd a),
    fun a b e => hi a b (iso_metric e), hc⟩

end RootedBallCounts.Caterpillar
