import TripleReports.Basic
import TripleReports.Cap

/-!
# Computing a clipped distance on five vertices

At the level of the global clipped distance the chosen edge belongs to
a large component. Starting with its endpoints, add adjacent vertices until
the induced graph has five vertices. That restriction attains the maximum.
-/

namespace TripleReports

variable {V : Type} {G : SimpleGraph V} {x y : V} {S : Finset V}

/-- A cut separating a vertex from part of its component has a crossing edge. -/
private theorem crossing (hx : x ∈ S)
    (small : S.card < Nat.card {v // G.Reachable x v}) :
    ∃ u ∈ S, ∃ v ∉ S, G.Adj u v := by
  by_contra none
  have closed : ∀ ⦃u v⦄, u ∈ S → G.Adj u v → v ∈ S := by
    intro u v hu edge
    by_contra hv
    exact none ⟨u, hu, v, hv, edge⟩
  let f : {v // G.Reachable x v} → S := fun v =>
    ⟨v.val, of_reachable (P := fun u => u ∈ S) hx closed v.property⟩
  have inj : Function.Injective f := fun _ _ eq =>
    Subtype.ext (congrArg (fun u : S => u.val) eq)
  exact small.not_ge ((Nat.card_le_card_of_injective f inj).trans_eq (Nat.card_eq_finsetCard S))

/-- An induced connected set containing both endpoints. -/
private def Joined (G : SimpleGraph V) (x y : V) (n : ℕ) : Prop :=
  ∃ S : Finset V, S.card = n ∧ ∃ hx : x ∈ S, y ∈ S ∧
    ∀ z : S, (G.induce (↑S : Set V)).Reachable ⟨x, hx⟩ z

private theorem Joined.grow {n : ℕ} (h : Joined G x y n)
    (small : n < Nat.card {v // G.Reachable x v}) : Joined G x y (n + 1) := by
  classical
  obtain ⟨S, size, hx, hy, reach⟩ := h
  obtain ⟨u, hu, v, hv, edge⟩ := crossing hx (size.trans_lt small)
  let T := insert v S
  have inc : (↑S : Set V) ⊆ (↑T : Set V) :=
    Finset.coe_subset.mpr (fun _ hz => Finset.mem_insert_of_mem hz)
  have old (a : V) (ha : a ∈ S) :
      (G.induce (↑T : Set V)).Reachable ⟨x, inc hx⟩ ⟨a, inc ha⟩ :=
    (reach ⟨a, ha⟩).map (G.induceHomOfLE inc).toHom
  refine ⟨T, ?_, inc hx, inc hy, ?_⟩
  · exact (Finset.card_insert_of_notMem hv).trans (congrArg (· + 1) size)
  · rintro ⟨w, hw⟩
    rcases Finset.mem_insert.mp hw with eq | mem
    · subst w
      exact (old u hu).trans (SimpleGraph.Adj.reachable edge)
    · exact old w mem

/-- Inside a component of size at least five, every edge is covered by an
induced connected graph on exactly five vertices. -/
theorem connected_five_set (edge : G.Adj x y) (big : 5 ≤ Nat.card {v // G.Reachable x v}) :
    ∃ S : Finset V, S.card = 5 ∧ ∃ hx : x ∈ S, y ∈ S ∧
      ∀ z : S, (G.induce (↑S : Set V)).Reachable ⟨x, hx⟩ z := by
  classical
  have pair : Joined G x y 2 := by
    refine ⟨{x, y}, Finset.card_pair edge.ne, by simp, by simp, ?_⟩
    rintro ⟨z, hz⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact .rfl
    · exact SimpleGraph.Adj.reachable edge
  have three := pair.grow (by omega)
  have four := three.grow (by omega)
  exact four.grow (by omega)

variable {d : V → V → ℝ} {t : ℝ}

/-- Restrict both indices to the selected vertices. -/
def restrictArray (d : V → V → ℝ) (S : Finset V) (i j : S) : ℝ := d i.val j.val

theorem long_restrict (d : V → V → ℝ) (S : Finset V) (t : ℝ) :
    long (restrictArray d S) t = (long d t).induce (↑S : Set V) := by
  ext i j
  exact ⟨fun e => ⟨mt Subtype.ext e.1, e.2⟩,
    fun e => ⟨fun eq => e.1 (congrArg Subtype.val eq), e.2⟩⟩

variable [Fintype V]

/-- Passing from a restriction to the full graph cannot shrink the component. -/
theorem Big.of_restrict {i : S} (h : Big (restrictArray d S) t i) : Big d t i.val := by
  unfold Big at h
  rw [long_restrict] at h
  let f : {v : S // ((long d t).induce (↑S : Set V)).Reachable i v} →
      {v : V // (long d t).Reachable i.val v} :=
    fun v => ⟨v.val.val, v.property.map (SimpleGraph.Embedding.induce (↑S : Set V)).toHom⟩
  have inj : Function.Injective f := fun _ _ eq =>
    Subtype.ext (Subtype.ext (congrArg (fun v : {v // (long d t).Reachable i.val v} => v.val) eq))
  exact h.trans (Nat.card_le_card_of_injective f inj)

theorem cap_restrict_le (hn : 5 ≤ Fintype.card V) (hd : ∀ a b, 0 ≤ d a b)
    (hs : 5 ≤ S.card) (i : S) : cap (restrictArray d S) i ≤ cap d i.val := by
  have size : 5 ≤ Fintype.card S := by rwa [Fintype.card_coe]
  have pos (a b : S) : 0 ≤ restrictArray d S a b := hd _ _
  exact (le_cap hn hd _ _).mpr (((le_cap size pos i _).mp le_rfl).of_restrict)

/-- Each restricted clipped value is bounded by its global counterpart. -/
theorem clip_restrict_le (hn : 5 ≤ Fintype.card V) (hd : ∀ a b, 0 ≤ d a b)
    (hs : 5 ≤ S.card) (i j : S) :
    clip (restrictArray d S) i j ≤ clip d i.val j.val :=
  min_le_min le_rfl (min_le_min (cap_restrict_le hn hd hs i) (cap_restrict_le hn hd hs j))

/-- A five-element restriction attaining the global clipped distance. -/
theorem clip_restrict_eq (hn : 5 ≤ Fintype.card V) (hd : IsMetric d) (ne : x ≠ y) :
    ∃ S : Finset V, S.card = 5 ∧ ∃ (hx : x ∈ S) (hy : y ∈ S),
      clip (restrictArray d S) ⟨x, hx⟩ ⟨y, hy⟩ = clip d x y := by
  let t := clip d x y
  have xy : (long d t).Adj x y :=
    ⟨ne, clip_le d x y, (clip_le d x y).trans_eq (hd.symm x y)⟩
  have large := (le_cap hn hd.nonneg x t).mp (clip_le_cap_left d x y)
  obtain ⟨S, card, hx, hy, reach⟩ := connected_five_set xy large
  let i : S := ⟨x, hx⟩
  let j : S := ⟨y, hy⟩
  have all : ∀ z : S, (long (restrictArray d S) t).Reachable i z := by
    rw [long_restrict]
    exact reach
  have size : 5 ≤ Fintype.card S := by rw [Fintype.card_coe, card]
  have localBig : Big (restrictArray d S) t i := by
    let f : S → {z : S // (long (restrictArray d S) t).Reachable i z} :=
      fun z => ⟨z, all z⟩
    have inj : Function.Injective f := fun _ _ eq =>
      congrArg (fun z : {z : S // (long (restrictArray d S) t).Reachable i z} => z.val) eq
    rw [← Nat.card_eq_fintype_card] at size
    exact size.trans (Nat.card_le_card_of_injective f inj)
  have e : (long (restrictArray d S) t).Adj i j := by
    rw [long_restrict]
    exact xy
  have pos (a b : S) : 0 ≤ restrictArray d S a b := hd.nonneg _ _
  have kept := (long_clip_adj size pos i j t).mpr ⟨e, localBig⟩
  exact ⟨S, card, hx, hy, le_antisymm (clip_restrict_le hn hd.nonneg card.ge i j) kept.2.1⟩

/-- A clipped distance is the maximum of the clipped distances on all
five-element restrictions containing the chosen pair. -/
theorem clip_local_max (hn : 5 ≤ Fintype.card V) (hd : IsMetric d) (ne : x ≠ y) :
    IsGreatest {r : ℝ | ∃ S : Finset V, S.card = 5 ∧ ∃ (hx : x ∈ S) (hy : y ∈ S),
      clip (restrictArray d S) ⟨x, hx⟩ ⟨y, hy⟩ = r} (clip d x y) := by
  refine ⟨clip_restrict_eq hn hd ne, ?_⟩
  rintro _ ⟨S, card, hx, hy, rfl⟩
  exact clip_restrict_le hn hd.nonneg card.ge ⟨x, hx⟩ ⟨y, hy⟩

end TripleReports
