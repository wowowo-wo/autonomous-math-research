import LevelTrees.ClosureCuts
import LevelTrees.UpperBasic

/-! # An exchange argument for strict cut minima

A pair joined by an edge set can replace some crossing edge
of that set on any cut separating the pair. The proof adjusts
the cut when a proposed exchange fails.
-/

namespace LevelTrees
open Upper Finset
open scoped Classical
noncomputable section

variable {V : Type} {d : Table V} {A : Finset V} {T : Edges V} {x y : V}

theorem IsMetric.upper (hd : IsMetric d) : Metric d :=
  ⟨hd.nn,hd.symm,hd.diag,fun x y z => hd.tri x z y⟩

private theorem xor_both : ∀ a b p q : Bool, a ≠ b → p ≠ q → (a ^^ p) = (b ^^ q) := by
  decide

/-- If a proposed replacement disconnects the old endpoints, the
separating cut witnesses a change of colors which removes only that
edge from the current list of crossing edges. -/
theorem exchange [DecidableEq V] (join : Joined T x y) (c : V → Bool) (sep : c x ≠ c y) :
    ∃ e ∈ T, c e.1 ≠ c e.2 ∧ Joined (insert (x,y) (T.erase e)) e.1 e.2 := by
  induction n : (T.filter fun e => c e.1 ≠ c e.2).card using Nat.strong_induction_on
      generalizing c with
  | ind k ih =>
    obtain ⟨e,he,bad⟩ : ∃ e ∈ T, c e.1 ≠ c e.2 := by
      by_contra h
      push Not at h
      exact sep (join.agree h)
    by_cases good : Joined (insert (x,y) (T.erase e)) e.1 e.2
    · exact ⟨e,he,bad,good⟩
    unfold Joined at good
    push Not at good
    obtain ⟨P,stable,cut⟩ := good
    let c' (z) := c z ^^ decide (P z)
    have same (u v : V) (h : P u ↔ P v) : c' u = c' v ↔ c u = c v := by
      unfold c'
      rw [decide_eq_decide.mpr h,Bool.xor_left_inj]
    have off : c' e.1 = c' e.2 := xor_both _ _ _ _ bad (mt decide_eq_decide.mp (by tauto))
    have diff : c' x ≠ c' y := mt (same x y (stable _ (mem_insert_self _ _))).mp sep
    have sub : (T.filter fun j => c' j.1 ≠ c' j.2) ⊆ T.filter fun j => c j.1 ≠ c j.2 := by
      intro j hj
      obtain ⟨hj,p⟩ := mem_filter.mp hj
      have ne : j ≠ e := fun a => p (a.symm ▸ off)
      have g := stable j (mem_insert_of_mem (mem_erase.mpr ⟨ne,hj⟩))
      exact mem_filter.mpr ⟨hj, mt (same _ _ g).mpr p⟩
    have lt : (T.filter fun j => c' j.1 ≠ c' j.2).card < k := by
      rw [← n]
      exact card_lt_card ((ssubset_iff_of_subset sub).mpr
        ⟨e,mem_filter.mpr ⟨he,bad⟩,fun h => (mem_filter.mp h).2 off⟩)
    obtain ⟨j,hj,p,g⟩ := ih _ lt c' diff rfl
    exact ⟨j,hj,(mem_filter.mp (sub (mem_filter.mpr ⟨hj,p⟩))).2,g⟩

theorem exchange_span [DecidableEq V] (hs : Span T A) (hx : x ∈ A) (hy : y ∈ A)
    (c : V → Bool) (sep : c x ≠ c y) :
    ∃ e ∈ T, c e.1 ≠ c e.2 ∧ Span (insert (x,y) (T.erase e)) A := by
  obtain ⟨e,he,p,link⟩ := exchange (hs.join x hx y hy) c sep
  refine ⟨e,he,p,?_,?_⟩
  · intro j hj
    rcases mem_insert.mp hj with rfl|h
    · exact ⟨hx,hy⟩
    exact hs.inside _ (mem_erase.mp h).2
  intro i hi j hj
  refine (hs.join i hi j hj).of_map fun z hz => ?_
  by_cases eq : z = e
  · subst z
    exact link
  exact Joined.edge (mem_insert_of_mem (mem_erase.mpr ⟨eq,hz⟩))

variable [Fintype V]

theorem forced (hd : IsMetric d) (hs : Span T A) (best : length d T = mst d A)
    (hx : x ∈ A) (hy : y ∈ A) (c : V → Bool) (sep : c x ≠ c y)
    (small : ∀ u ∈ A, ∀ v ∈ A, c u ≠ c v →
      ¬(u = x ∧ v = y) → ¬(u = y ∧ v = x) → d x y < d u v) :
    (x,y) ∈ T ∨ (y,x) ∈ T := by
  obtain ⟨⟨u,v⟩,he,cross,new⟩ := exchange_span hs hx hy c sep
  obtain ⟨hu,hv⟩ := hs.inside _ he
  by_contra fail
  push Not at fail
  have lt := small u hu v hv cross (fun h => fail.1 (by rw [← h.1,← h.2]; exact he))
    (fun h => fail.2 (by rw [← h.1,← h.2]; exact he))
  have weak := (mst_best d A).2 _ new
  have cost := length_insert hd.upper (T.erase (u,v)) x y
  have drop : length d (T.erase (u,v)) + d u v = length d T :=
    sum_erase_add T (fun e => d e.1 e.2) he
  linarith only [lt,weak,cost,drop,best]

end
end LevelTrees
