import HubLabels.Region

/-!
# Joining orders on the pieces left by a deletion

The deleted vertices have level zero. A surviving vertex has its local
rank plus one as level. Breaking ties by a fixed enumeration of all vertices
interleaves the orders of distinct pieces without changing any local order.
-/

namespace HubLabels

open Finset

variable {V : Type*}

/-- Refine levels to distinct ranks. Equal levels can be ordered arbitrarily. -/
theorem refine_levels [Fintype V] (level : V → ℕ) :
    ∃ r : V → ℕ, Function.Injective r ∧ ∀ x y, r x ≤ r y → level x ≤ level y := by
  let e := Fintype.equivFin V
  let r (x : V) := level x * Fintype.card V + (e x).val
  have reflect (x y : V) (hle : r x ≤ r y) : level x ≤ level y := by
    by_contra! h
    have hlt : r y < r x := calc
      r y < level y * Fintype.card V + Fintype.card V :=
        Nat.add_lt_add_left (e y).isLt _
      _ = (level y).succ * Fintype.card V := (Nat.succ_mul _ _).symm
      _ ≤ level x * Fintype.card V := Nat.mul_le_mul_right _ h
      _ ≤ r x := Nat.le_add_right _ _
    exact hlt.not_ge hle
  refine ⟨r, ?_, reflect⟩
  intro x y he
  have hl := le_antisymm (reflect x y he.le) (reflect y x he.ge)
  unfold r at he
  rw [hl] at he
  exact e.injective (Fin.ext (Nat.add_left_cancel he))

variable {G : SimpleGraph V} {N S U A B : Finset V} {x y : V}

/-- Starting in a closed piece confines every step to that piece. The
route can then be read in any region containing its allowed vertices there. -/
theorem follow_in_piece (h : ClosedIn G N U) (hx : x ∈ U)
    (p : Route G A x y) (ha : A ⊆ N) (hb : ∀ z ∈ A, z ∈ U → z ∈ B) :
    Route G B x y := by
  induction p with
  | start hstart => exact .start (hb _ hstart hx)
  | step prior edge hz ih =>
    have hzU := h.follow hx ((prior.step edge hz).mono ha)
    exact ih.step edge (hb _ hz hzU)

variable [DecidableEq V]

/-- A hub outside the deletion set has a witnessing route avoiding the
deletion set. This route stays in the starting piece and witnesses a local hub. -/
private theorem hubs_after_deletion {r level localRank : V → ℕ}
    (h : Piece G (N \ S) U) (hx : x ∈ U)
    (href : ∀ x y, r x ≤ r y → level x ≤ level y)
    (hzero : ∀ y ∈ S, level y = 0)
    (hpos : ∀ y ∈ N \ S, 0 < level y)
    (hlocal : ∀ y ∈ U, level y = localRank y + 1) :
    hubs G N r x ⊆ S ∪ hubs G U localRank x := by
  intro v hv
  by_cases hvs : v ∈ S
  · exact mem_union_left _ hvs
  obtain ⟨hvN, p⟩ := hubs_mem.mp hv
  have hvpos := hpos v (mem_sdiff.mpr ⟨hvN, hvs⟩)
  have ha : (N.filter fun y => r v ≤ r y) ⊆ N \ S := by
    intro y hy
    obtain ⟨hyN, hyR⟩ := mem_filter.mp hy
    exact mem_sdiff.mpr ⟨hyN, fun hs =>
      hvpos.not_ge ((href v y hyR).trans_eq (hzero y hs))⟩
  have hvU := h.closed.follow hx (p.mono ha)
  refine mem_union_right _ (hubs_mem.mpr ⟨hvU, follow_in_piece h.closed hx p ha ?_⟩)
  intro z hz hzU
  have hle := href v z (mem_filter.mp hz).2
  rw [hlocal v hvU, hlocal z hzU] at hle
  exact mem_filter.mpr ⟨hzU, Nat.le_of_succ_le_succ hle⟩

variable [Fintype V] {c b : V → ℝ}

/-- Query the deletion set first, then use the orders on the remaining pieces.
Pay for all deleted vertices once in the budget of each surviving vertex. -/
theorem delete_order (hc : ∀ x, 0 < c x) (ss : S ⊆ N)
    (gone : ∀ x ∈ S, price c S ≤ b x)
    (rest : ∀ U, Piece G (N \ S) U → GoodOrder G U c (fun x => b x - price c S)) :
    GoodOrder G N c b := by
  classical
  let ranks (U : Finset V) : V → ℕ :=
    if h : Piece G (N \ S) U then Classical.choose (rest U h) else fun _ => 0
  have hcost (U : Finset V) (hu : Piece G (N \ S) U) :
      ∀ x ∈ U, price c (hubs G U (ranks U) x) ≤ b x - price c S := by
    simp only [ranks, dite_eq_left hu]
    exact (Classical.choose_spec (rest U hu)).2
  let level (x : V) :=
    if hx : x ∈ N \ S then ranks (Classical.choose (exists_piece G hx)) x + 1 else 0
  have hfirst : (N.filter fun x => level x = 0) = S := by
    ext x
    by_cases hs : x ∈ S
    · simp [level, hs, ss hs]
    · by_cases hn : x ∈ N <;> simp [level, hs, hn]
  have hzero (x) (hx : x ∈ S) : level x = 0 := by
    rw [← hfirst] at hx
    exact (mem_filter.mp hx).2
  have hpos (x) (hx : x ∈ N \ S) : 0 < level x := by
    simp only [level, dite_eq_left hx, Nat.zero_lt_succ]
  have hlocal (U : Finset V) (hu : Piece G (N \ S) U) (x : V) (hx : x ∈ U) :
      level x = ranks U x + 1 := by
    obtain ⟨hpart, hmem⟩ := Classical.choose_spec (exists_piece G (hu.sub hx))
    have he := hpart.eq_of_hit hu (not_disjoint_iff.mpr ⟨x, hmem, hx⟩)
    simp only [level, dite_eq_left (hu.sub hx), he]
  obtain ⟨r, hinj, href⟩ := refine_levels level
  refine ⟨r, hinj.injOn, ?_⟩
  intro x hx
  have bound {T : Finset V} (h : hubs G N r x ⊆ T) : price c (hubs G N r x) ≤ price c T :=
    sum_le_sum_of_subset_of_nonneg h (fun y _ _ => (hc y).le)
  by_cases hs : x ∈ S
  · refine (bound ?_).trans (gone x hs)
    intro v hv
    obtain ⟨hvN, p⟩ := hubs_mem.mp hv
    have hle := href v x (mem_filter.mp p.left).2
    rw [← hfirst]
    exact mem_filter.mpr ⟨hvN, Nat.eq_zero_of_le_zero (hle.trans_eq (hzero x hs))⟩
  · obtain ⟨U, hu, hxU⟩ := exists_piece G (mem_sdiff.mpr ⟨hx, hs⟩)
    have hd : Disjoint S (hubs G U (ranks U) x) :=
      disjoint_of_subset_right ((hubs_sub _ _ _ _).trans hu.sub) disjoint_sdiff
    calc
      price c (hubs G N r x) ≤ price c (S ∪ hubs G U (ranks U) x) :=
        bound (hubs_after_deletion hu hxU href hzero hpos (hlocal U hu))
      _ = price c S + price c (hubs G U (ranks U) x) := sum_union hd
      _ ≤ b x := le_sub_iff_add_le'.mp (hcost U hu x hxU)

/-- Orders on disjoint connected pieces can be combined without any extra cost. -/
theorem pieces_order (hc : ∀ x, 0 < c x)
    (rest : ∀ U, Piece G N U → GoodOrder G U c b) : GoodOrder G N c b := by
  apply delete_order (S := ∅) hc (empty_subset N)
  · simp
  · simpa [price] using rest

end HubLabels
