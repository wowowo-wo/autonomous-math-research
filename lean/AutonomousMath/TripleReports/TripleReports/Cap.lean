import TripleReports.Step
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max

/-!
# Clipping at the highest level with a large component

For a finite nonnegative array on at least five vertices, the cap at each
vertex is attained. At each level clipping retains every large component
and discards the edges of smaller components. Symmetry and the triangle
inequality are needed only for the geometric conclusions.
-/

namespace TripleReports

variable {V : Type} {d : V → V → ℝ} {s t : ℝ} {x y : V}

/-- The graph of entries at least `t`, requiring the bound in both directions. -/
def long (d : V → V → ℝ) (t : ℝ) : SimpleGraph V where
  Adj x y := x ≠ y ∧ t ≤ d x y ∧ t ≤ d y x
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The threshold component of `x` contains at least five vertices. -/
def Big (d : V → V → ℝ) (t : ℝ) (x : V) : Prop :=
  5 ≤ Nat.card {v // (long d t).Reachable x v}

theorem long_anti (d : V → V → ℝ) (le : s ≤ t) : long d t ≤ long d s :=
  fun _ _ h => ⟨h.1, le.trans h.2.1, le.trans h.2.2⟩

variable [Fintype V]

/-- Component cardinalities are monotone under inclusion of reachable vertices. -/
theorem component_size_le {A B : SimpleGraph V}
    (inc : ∀ ⦃z⦄, A.Reachable x z → B.Reachable y z) :
    Nat.card {v // A.Reachable x v} ≤ Nat.card {v // B.Reachable y v} := by
  let f : {v // A.Reachable x v} → {v // B.Reachable y v} := fun z => ⟨z.val, inc z.property⟩
  exact Nat.card_le_card_of_injective f
    (fun _ _ e => Subtype.ext (congrArg (fun z : {v // B.Reachable y v} => z.val) e))

theorem Big.mono (h : Big d t x) (le : s ≤ t) : Big d s x :=
  Nat.le_trans h (component_size_le fun _ hz => hz.mono (long_anti d le))

theorem Big.of_reachable (h : Big d t x) (xy : (long d t).Reachable x y) : Big d t y :=
  Nat.le_trans h (component_size_le fun _ hz => xy.symm.trans hz)

private theorem big_complete (hn : 5 ≤ Fintype.card V)
    (all : ∀ u v, u ≠ v → t ≤ d u v) (x : V) : Big d t x := by
  have reach (v : V) : (long d t).Reachable x v := by
    by_cases eq : x = v
    · exact eq ▸ SimpleGraph.Reachable.rfl
    · exact SimpleGraph.Adj.reachable ⟨eq, all x v eq, all v x (Ne.symm eq)⟩
  let f : V → {v // (long d t).Reachable x v} := fun v => ⟨v, reach v⟩
  rw [← Nat.card_eq_fintype_card] at hn
  exact hn.trans (Nat.card_le_card_of_injective f
    fun _ _ e => congrArg (fun z : {v // (long d t).Reachable x v} => z.val) e)

private noncomputable def levels (d : V → V → ℝ) : Finset ℝ :=
  Finset.univ.image (fun p : V × V => d p.1 p.2)

private theorem mem_levels (d : V → V → ℝ) (u v : V) : d u v ∈ levels d :=
  Finset.mem_image.mpr ⟨(u, v), Finset.mem_univ _, rfl⟩

private noncomputable def candidates (d : V → V → ℝ) (x : V) : Finset ℝ := by
  classical
  exact (levels d).filter fun s => Big d s x

/-- The largest attained entry level with a large component, or zero if none exists. -/
noncomputable def cap (d : V → V → ℝ) (x : V) : ℝ :=
  if h : (candidates d x).Nonempty then (candidates d x).max' h else 0

/-- A large component at any real threshold is large at some entry level above it. -/
private theorem witness (h : Big d t x) : ∃ s ∈ candidates d x, t ≤ s := by
  classical
  let S := (levels d).filter fun a => t ≤ a
  have mem {u v : V} (e : t ≤ d u v) : d u v ∈ S :=
    Finset.mem_filter.mpr ⟨mem_levels d u v, e⟩
  have ne : S.Nonempty := by
    by_contra empty
    apply not_cover_four h x x x x
    intro z hz
    exact Or.inl (of_reachable (A := long d t) (P := fun u => u = x) rfl
      (fun _ _ _ e => (empty ⟨_, mem e.2.1⟩).elim) hz)
  let s := S.min' ne
  have inc : long d t ≤ long d s := fun _ _ e =>
    ⟨e.1, S.min'_le _ (mem e.2.1), S.min'_le _ (mem e.2.2)⟩
  have hs : Big d s x := Nat.le_trans h (component_size_le fun _ hz => hz.mono inc)
  have sm := Finset.mem_filter.mp (S.min'_mem ne)
  exact ⟨s, Finset.mem_filter.mpr ⟨sm.1, hs⟩, sm.2⟩

/-- The cap has exactly the large thresholds as its lower interval. -/
theorem le_cap (hn : 5 ≤ Fintype.card V) (hd : ∀ x y, 0 ≤ d x y) (x : V) (t : ℝ) :
    t ≤ cap d x ↔ Big d t x := by
  classical
  obtain ⟨s, sm, _⟩ := witness (big_complete hn (fun u v _ => hd u v) x)
  have ne : (candidates d x).Nonempty := ⟨s, sm⟩
  rw [cap, dite_eq_left ne]
  constructor
  · intro le
    have hm := (candidates d x).max'_mem ne
    exact Big.mono (Finset.mem_filter.mp hm).2 le
  · intro large
    obtain ⟨u, um, tu⟩ := witness large
    exact tu.trans ((candidates d x).le_max' u um)

/-- Cap each entry at the levels of both endpoints. -/
noncomputable def clip (d : V → V → ℝ) (x y : V) : ℝ :=
  min (d x y) (min (cap d x) (cap d y))

theorem clip_le (d : V → V → ℝ) (x y : V) : clip d x y ≤ d x y :=
  min_le_left _ _

theorem clip_le_cap_left (d : V → V → ℝ) (x y : V) : clip d x y ≤ cap d x :=
  (min_le_right _ _).trans (min_le_left _ _)

theorem clip_le_cap_right (d : V → V → ℝ) (x y : V) : clip d x y ≤ cap d y :=
  (min_le_right _ _).trans (min_le_right _ _)

theorem clip_symm (hs : ∀ x y, d x y = d y x) (x y : V) : clip d x y = clip d y x := by
  unfold clip
  rw [hs x y, min_comm (cap d x)]

theorem cap_nonneg (hn : 5 ≤ Fintype.card V) (hd : ∀ x y, 0 ≤ d x y) (x : V) :
    0 ≤ cap d x :=
  (le_cap hn hd x 0).mpr (big_complete hn (fun u v _ => hd u v) x)

theorem clip_nonneg (hn : 5 ≤ Fintype.card V) (hd : ∀ x y, 0 ≤ d x y) (x y : V) :
    0 ≤ clip d x y :=
  le_min (hd x y) (le_min (cap_nonneg hn hd x) (cap_nonneg hn hd y))

theorem clip_self (hn : 5 ≤ Fintype.card V) (hd : ∀ x y, 0 ≤ d x y)
    (h0 : ∀ x, d x x = 0) (x : V) : clip d x x = 0 :=
  le_antisymm ((clip_le d x x).trans_eq (h0 x)) (clip_nonneg hn hd x x)

/-- A threshold edge survives exactly when it lies in a large component. -/
theorem long_clip_adj (hn : 5 ≤ Fintype.card V) (hd : ∀ x y, 0 ≤ d x y) (x y : V) (t : ℝ) :
    (long (clip d) t).Adj x y ↔ (long d t).Adj x y ∧ Big d t x := by
  constructor
  · intro e
    exact ⟨⟨e.1, e.2.1.trans (clip_le d x y), e.2.2.trans (clip_le d y x)⟩,
      (le_cap hn hd x t).mp (e.2.1.trans (clip_le_cap_left d x y))⟩
  · rintro ⟨e, hx⟩
    have cx := (le_cap hn hd x t).mpr hx
    have cy := (le_cap hn hd y t).mpr (hx.of_reachable e.reachable)
    exact ⟨e.1, le_min e.2.1 (le_min cx cy), le_min e.2.2 (le_min cy cx)⟩

/-- Clipping leaves all large threshold components intact. -/
theorem big_clip (hn : 5 ≤ Fintype.card V) (hd : ∀ x y, 0 ≤ d x y) (x : V) (t : ℝ) :
    Big (clip d) t x ↔ Big d t x := by
  constructor
  · have inc : long (clip d) t ≤ long d t :=
      fun u v e => ((long_clip_adj hn hd u v t).mp e).1
    exact fun h => Nat.le_trans h (component_size_le fun _ hz => hz.mono inc)
  · intro h
    refine Nat.le_trans h (component_size_le ?_)
    intro z hz
    refine (of_reachable (P := fun u => Big d t u ∧ (long (clip d) t).Reachable x u)
      ⟨h, .rfl⟩ ?_ hz).2
    intro u v hu e
    exact ⟨hu.1.of_reachable e.reachable,
      hu.2.trans ((long_clip_adj hn hd u v t).mpr ⟨e, hu.1⟩).reachable⟩

theorem cap_clip (hn : 5 ≤ Fintype.card V) (hd : ∀ x y, 0 ≤ d x y) (x : V) :
    cap (clip d) x = cap d x := by
  have eq (t : ℝ) : t ≤ cap (clip d) x ↔ t ≤ cap d x := by
    rw [le_cap hn (clip_nonneg hn hd), le_cap hn hd, big_clip hn hd]
  exact le_antisymm ((eq _).mp le_rfl) ((eq _).mpr le_rfl)

theorem clip_idem (hn : 5 ≤ Fintype.card V) (hd : ∀ x y, 0 ≤ d x y) :
    clip (clip d) = clip d := by
  funext x y
  change min (clip d x y) (min (cap (clip d) x) (cap (clip d) y)) = clip d x y
  rw [cap_clip hn hd x, cap_clip hn hd y]
  exact min_eq_left (min_le_right _ _)

/-- Finiteness gives a common positive gap above any fixed level. -/
private theorem gap (d : V → V → ℝ) (c : ℝ) :
    ∃ s, c < s ∧ ∀ u v, c < d u v → s ≤ d u v := by
  let S := (levels d).filter fun a => c < a
  have mem {u v : V} (e : c < d u v) : d u v ∈ S :=
    Finset.mem_filter.mpr ⟨mem_levels d u v, e⟩
  by_cases ne : S.Nonempty
  · exact ⟨S.min' ne, (Finset.mem_filter.mp (S.min'_mem ne)).2,
      fun _ _ e => S.min'_le _ (mem e)⟩
  · obtain ⟨s, cs⟩ := exists_gt c
    exact ⟨s, cs, fun _ _ e => (ne ⟨_, mem e⟩).elim⟩

theorem cap_pos (hn : 5 ≤ Fintype.card V) (hd : ∀ x y, 0 ≤ d x y)
    (hp : ∀ x y, x ≠ y → 0 < d x y) (x : V) : 0 < cap d x := by
  obtain ⟨s, pos, low⟩ := gap d 0
  exact pos.trans_le ((le_cap hn hd x s).mpr
    (big_complete hn (fun u v ne => low u v (hp u v ne)) x))

theorem clip_pos (hn : 5 ≤ Fintype.card V) (hd : ∀ x y, 0 ≤ d x y)
    (hp : ∀ x y, x ≠ y → 0 < d x y) (x y : V) (ne : x ≠ y) : 0 < clip d x y :=
  lt_min (hp x y ne) (lt_min (cap_pos hn hd hp x) (cap_pos hn hd hp y))

/-- For a symmetric array either endpoint's cap suffices. At every relevant
threshold the two vertices belong to the same component. -/
theorem clip_left (hn : 5 ≤ Fintype.card V) (hd : ∀ x y, 0 ≤ d x y)
    (hs : ∀ x y, d x y = d y x) (x y : V) : clip d x y = min (d x y) (cap d x) := by
  refine le_antisymm (le_min (clip_le d x y) (clip_le_cap_left d x y)) ?_
  let t := min (d x y) (cap d x)
  have low : t ≤ d x y := min_le_left _ _
  have cx : t ≤ cap d x := min_le_right _ _
  have reach : (long d t).Reachable x y := by
    by_cases eq : x = y
    · exact eq ▸ SimpleGraph.Reachable.rfl
    · exact SimpleGraph.Adj.reachable ⟨eq, low, low.trans_eq (hs x y)⟩
  have big := ((le_cap hn hd x t).mp cx).of_reachable reach
  exact le_min low (le_min cx ((le_cap hn hd y t).mpr big))

theorem clip_right (hn : 5 ≤ Fintype.card V) (hd : ∀ x y, 0 ≤ d x y)
    (hs : ∀ x y, d x y = d y x) (x y : V) : clip d x y = min (d x y) (cap d y) := by
  rw [clip_symm hs, clip_left hn hd hs, hs y x]

/-- A capped leg already bounds the opposite edge. If neither leg is capped,
the original triangle inequality applies. -/
theorem clip_triangle (hn : 5 ≤ Fintype.card V) (hd : ∀ x y, 0 ≤ d x y)
    (hs : ∀ x y, d x y = d y x) (ht : ∀ x y z, d x z ≤ d x y + d y z)
    (x y z : V) : clip d x z ≤ clip d x y + clip d y z := by
  rcases le_total (cap d x) (d x y) with hx | hx
  · rw [clip_left hn hd hs x y, min_eq_right hx]
    exact (clip_le_cap_left d x z).trans (le_add_of_nonneg_right (clip_nonneg hn hd y z))
  rcases le_total (cap d z) (d y z) with hz | hz
  · rw [clip_right hn hd hs y z, min_eq_right hz]
    exact (clip_le_cap_right d x z).trans (le_add_of_nonneg_left (clip_nonneg hn hd x y))
  rw [clip_left hn hd hs x y, clip_right hn hd hs y z, min_eq_left hx, min_eq_left hz]
  exact (clip_le d x z).trans (ht x y z)

/-- Edges whose entries decrease strictly in both directions. -/
def shrunk (d : V → V → ℝ) : SimpleGraph V where
  Adj x y := x ≠ y ∧ clip d x y < d x y ∧ clip d y x < d y x
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem shrunk_adj (hs : ∀ x y, d x y = d y x) (x y : V) :
    (shrunk d).Adj x y ↔ x ≠ y ∧ clip d x y < d x y := by
  refine ⟨fun e => ⟨e.1, e.2.1⟩, ?_⟩
  rintro ⟨ne, lt⟩
  exact ⟨ne, lt, by rwa [clip_symm hs y x, hs y x]⟩

theorem shrunk_cap (hn : 5 ≤ Fintype.card V) (hd : ∀ x y, 0 ≤ d x y)
    (hs : ∀ x y, d x y = d y x) (e : (shrunk d).Adj x y) :
    clip d x y = cap d x ∧ cap d x = cap d y := by
  have lt := e.2.1
  have eq {c : ℝ} (h : clip d x y = min (d x y) c) : clip d x y = c := by
    rcases le_total c (d x y) with hc | hc
    · exact h.trans (min_eq_right hc)
    · exact (lt.ne (h.trans (min_eq_left hc))).elim
  have cx := eq (clip_left hn hd hs x y)
  exact ⟨cx, cx.symm.trans (eq (clip_right hn hd hs x y))⟩

/-- Strictly decreased pairs lie inside disjoint blocks of at most four vertices. -/
theorem shrunk_small (hn : 5 ≤ Fintype.card V) (hd : ∀ x y, 0 ≤ d x y)
    (hs : ∀ x y, d x y = d y x) (x : V) :
    Nat.card {v // (shrunk d).Reachable x v} ≤ 4 := by
  obtain ⟨s, above, low⟩ := gap d (cap d x)
  have inc : ∀ ⦃z⦄, (shrunk d).Reachable x z → (long d s).Reachable x z := by
    intro z hz
    refine (of_reachable (P := fun u => cap d x = cap d u ∧ (long d s).Reachable x u)
      ⟨rfl, .rfl⟩ ?_ hz).2
    intro u v hu e
    obtain ⟨eq, caps⟩ := shrunk_cap hn hd hs e
    have uv := low u v ((hu.1.trans eq.symm).trans_lt e.2.1)
    exact ⟨hu.1.trans caps, hu.2.trans
      (SimpleGraph.Adj.reachable ⟨e.ne, uv, uv.trans_eq (hs u v)⟩)⟩
  have small : ¬ Big d s x := fun big => above.not_ge ((le_cap hn hd x s).mpr big)
  exact Nat.le_of_lt_succ (lt_of_not_ge (fun h => small (h.trans (component_size_le inc))))

end TripleReports
