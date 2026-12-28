import FlowPositive
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum

/-! A path is stored by its endpoints and set of edges. The inductive
witness records a traversal with no repeated vertex in an undirected
multigraph. Distance is capped to allow disconnected graphs. -/
noncomputable section
namespace FlowLift.Graph
open Finset
variable {A V E : Type} (G : Graph A V E)

def Edge (e : E) (u v : V) : Prop :=
  (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u)

theorem flip {e : E} {u v : V} (h : G.Edge e u v) : G.Edge e v u := h.symm

variable [DecidableEq E]

inductive Path : V → V → Finset E → Prop
  | nil (v : V) : Path v v ∅
  | cons {u v z : V} {e : E} {p : Finset E} (h : G.Edge e u v)
      (t : Path v z p) (hne : u ≠ z)
      (fresh : ∀ d ∈ p, G.src d ≠ u ∧ G.dst d ≠ u) : Path u z (insert e p)

variable {G} {u v z : V} {p q : Finset E} {e : E}

omit [DecidableEq E] in
theorem freshEdge (h : G.Edge e u v)
    (hf : ∀ d ∈ p, G.src d ≠ u ∧ G.dst d ≠ u) : e ∉ p := by
  intro he
  rcases h with h|h
  · exact (hf e he).1 h.1
  · exact (hf e he).2 h.2

theorem Path.suffix (h : G.Path v z p) {u : V}
    (hu : u = z ∨ ∃ d ∈ p, G.src d = u ∨ G.dst d = u) :
    ∃ r ⊆ p, G.Path u z r := by
  induction h with
  | nil x =>
    have : u = x := by simpa using hu
    subst u
    exact ⟨∅, Subset.rfl, .nil _⟩
  | @cons x y z e p h t _ _ ih =>
    by_cases he : u = x
    · subst u
      exact ⟨_, Subset.rfl, .cons h t ‹_› ‹_›⟩
    have hs : p ⊆ insert e p := subset_insert _ _
    by_cases hy : u = y
    · subst u
      exact ⟨_, hs, t⟩
    have H : u = z ∨ ∃ d ∈ p, G.src d = u ∨ G.dst d = u := by
      rcases hu with H | ⟨d, hd, H⟩
      · exact Or.inl H
      rcases mem_insert.mp hd with rfl | hd
      · rcases h with h|h <;> rcases H with H|H <;> grind
      exact Or.inr ⟨d, hd, H⟩
    obtain ⟨r, hr, tr⟩ := ih H
    exact ⟨r, hr.trans hs, tr⟩

theorem Path.prepend (h : G.Path v z p) (hedge : G.Edge e u v) :
    ∃ r ⊆ insert e p, G.Path u z r := by
  by_cases hf : u = z ∨ ∃ d ∈ p, G.src d = u ∨ G.dst d = u
  · obtain ⟨r, hr, h⟩ := h.suffix hf
    exact ⟨r, hr.trans (subset_insert _ _), h⟩
  push Not at hf
  exact ⟨_, Subset.rfl, .cons hedge h hf.1 hf.2⟩

theorem Path.join (h : G.Path u v p) (k : G.Path v z q) :
    ∃ r ⊆ p ∪ q, G.Path u z r := by
  induction h with
  | nil => exact ⟨q, subset_union_right, k⟩
  | @cons x y w e p h _ _ _ ih =>
    obtain ⟨r, hr, t⟩ := ih k
    obtain ⟨s, hs, t⟩ := t.prepend h
    rw [insert_union]
    exact ⟨s, hs.trans (insert_subset_insert e hr), t⟩

theorem single (h : G.Edge e u v) : ∃ r ⊆ {e}, G.Path u v r :=
  (Path.nil (G := G) v).prepend h

theorem Path.reversed (h : G.Path u v p) : ∃ r ⊆ p, G.Path v u r := by
  induction h with
  | nil => exact ⟨_, Subset.rfl, .nil _⟩
  | @cons x y w e p h _ _ _ ih =>
    obtain ⟨r, hr, t⟩ := ih
    obtain ⟨s, hs, f⟩ := single (G.flip h)
    obtain ⟨d, hd, d'⟩ := t.join f
    refine ⟨d, hd.trans ?_, d'⟩
    exact union_subset (hr.trans (subset_insert _ _))
      (hs.trans (singleton_subset_iff.mpr (mem_insert_self _ _)))

theorem Path.triangle (h : G.Path u v p) (r : PM V) :
    r.d u v ≤ ∑ e ∈ p, r.d (G.src e) (G.dst e) := by
  induction h with
  | nil => simp [r.diag]
  | @cons x y w e p h _ _ hf ih =>
    rw [sum_insert (freshEdge h hf)]
    have he : r.d (G.src e) (G.dst e) = r.d x y := by
      rcases h with h|h
      · rw [h.1, h.2]
      rw [h.1, h.2, r.symm]
    rw [he]
    exact (r.tri x y w).trans (add_le_add le_rfl ih)

variable [Fintype E]

theorem minimum (G : Graph A V E) (l : E → ℝ) (K : ℝ) (x y : V) :
    ∃ b : ℝ, (b = K ∨ ∃ p, G.Path x y p ∧ b = ∑ e ∈ p, l e) ∧
      b ≤ K ∧ ∀ p, G.Path x y p → b ≤ ∑ e ∈ p, l e := by
  classical
  let t := (univ : Finset (Finset E)).filter (G.Path x y)
  let s := insert K (t.image fun p => ∑ e ∈ p, l e)
  have hk : K ∈ s := mem_insert_self _ _
  have hn : s.Nonempty := ⟨K, hk⟩
  refine ⟨s.min' hn, ?_, min'_le _ _ hk, fun p h => min'_le _ _ ?_⟩
  · have h := s.min'_mem hn
    simpa [s, t, eq_comm] using h
  · exact mem_insert_of_mem (mem_image_of_mem _ (show p ∈ t from
      mem_filter.mpr ⟨mem_univ _, h⟩))

/-- Capped shortest-path pseudometric for arbitrary nonnegative edge lengths.
Every distance below the cap is realized by a simple path. -/
theorem shortest (G : Graph A V E) (l : E → ℝ) (hl : ∀ e, 0 ≤ l e)
    (K : ℝ) (hk : 0 ≤ K) :
    ∃ r : PM V, (∀ e, r.d (G.src e) (G.dst e) ≤ l e) ∧
      ∀ x y, r.d x y = K ∨ ∃ p, G.Path x y p ∧ r.d x y = ∑ e ∈ p, l e := by
  choose d hd using minimum G l K
  have nn (x y) : 0 ≤ d x y := by
    rcases (hd x y).1 with h|⟨_, _, h⟩
    · exact h ▸ hk
    rw [h]
    exact sum_nonneg fun i _ => hl i
  have diam (x y) : d x y ≤ K := (hd x y).2.1
  have upper {x y} {p q : Finset E} (h : G.Path x y p) (hp : p ⊆ q) :
      d x y ≤ ∑ e ∈ q, l e :=
    ((hd x y).2.2 p h).trans (sum_le_sum_of_subset_of_nonneg hp (fun i _ _ => hl i))
  have sym (x y) : d x y ≤ d y x := by
    rcases (hd y x).1 with h|⟨p, ht, h⟩
    · exact h ▸ diam _ _
    obtain ⟨q, hq, t⟩ := ht.reversed
    rw [h]
    exact upper t hq
  refine ⟨⟨d, nn, ?_, fun x y => le_antisymm (sym x y) (sym y x), ?_⟩, ?_, fun x y => (hd x y).1⟩
  · intro x
    exact le_antisymm (by simpa using (hd x x).2.2 ∅ (.nil x)) (nn x x)
  · intro x y z
    rcases (hd x y).1 with h|⟨p, hp, h⟩
    · linarith [diam x z, nn y z]
    rcases (hd y z).1 with h'|⟨q, hq, h'⟩
    · linarith [diam x z, nn x y]
    obtain ⟨r, hr, t⟩ := hp.join hq
    have hi : 0 ≤ ∑ e ∈ p ∩ q, l e := sum_nonneg fun i _ => hl i
    have hi' : (∑ e ∈ p ∪ q, l e) + (∑ e ∈ p ∩ q, l e) =
        (∑ e ∈ p, l e) + (∑ e ∈ q, l e) := sum_union_inter
    linarith [upper t hr]
  · intro e
    obtain ⟨q, hq, t⟩ := single (G := G) (e := e) (u := G.src e) (v := G.dst e)
      (Or.inl ⟨rfl, rfl⟩)
    simpa using upper t hq

#print axioms shortest
end FlowLift.Graph
