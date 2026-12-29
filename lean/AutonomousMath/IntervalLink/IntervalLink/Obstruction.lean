import IntervalLink.Basic
import Mathlib.Data.Fintype.Prod

/-! # Pairs with a separating cut on their own span -/
namespace IntervalLink
open Finset
variable {V : Type*} [LinearOrder V] {D : V → V → ℝ} {x y : V} {q : ℝ}

/-- A single list that contains the forced pairs. It need not serve the metric. -/
def Hits (D : V → V → ℝ) (E : Finset (V × V)) (q : ℝ) : Prop :=
  ∀ x y, Forced D q x y → (x,y) ∈ E ∨ (y,x) ∈ E

theorem Serves.hits {E : Finset (V × V)} (h : Serves D E q) : Hits D E q :=
  fun _ _ f => f.2 E h

def Wall (D : V → V → ℝ) (q : ℝ) (x y : V) (c : V → Prop) : Prop :=
  ¬ (c x ↔ c y) ∧ ∀ u v, u ∈ Set.Icc x y → v ∈ Set.Icc x y → D u v ≤ q * D x y →
    (u = x ∧ v = y) ∨ (u = y ∧ v = x) ∨ (c u ↔ c v)

theorem Wall.forced {c} (h : Wall D q x y c) (lt : x < y) : Forced D q x y := by
  refine ⟨lt, fun E he => ?_⟩
  by_contra b
  apply h.1
  apply he _ _ lt c
  intro u v mem hu hv d
  rcases h.2 u v hu hv d with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|e
  · exact (b (.inl mem)).elim
  · exact (b (.inr mem)).elim
  · exact e

theorem Forced.wall [Fintype V] (h : Forced D q x y) (hd : Metric D) (hq : 1 ≤ q) :
    ∃ c, Wall D q x y c := by
  classical
  let E := (univ : Finset (V × V)).filter fun e => e ≠ (x,y) ∧ e ≠ (y,x)
  have b : ¬ Serves D E q := by
    intro he
    rcases h.2 E he with r|r
    · exact (mem_filter.mp r).2.1 rfl
    · exact (mem_filter.mp r).2.2 rfl
  unfold Serves at b
  obtain ⟨u,b⟩ := not_forall.mp b
  obtain ⟨v,b⟩ := not_forall.mp b
  obtain ⟨lt,b⟩ := not_imp.mp b
  obtain ⟨c,b⟩ := not_forall.mp b
  obtain ⟨hc,ne⟩ := not_imp.mp b
  have p : u = x ∧ v = y := by
    by_contra f
    have r : (u,v) ∈ E := by
      refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
      · exact fun e => f (Prod.mk.inj e)
      · intro e
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        exact h.1.not_ge lt.le
    exact ne (hc u v r ⟨le_rfl,lt.le⟩ ⟨lt.le,le_rfl⟩
      (le_mul_of_one_le_left (hd.nonneg _ _) hq))
  obtain ⟨rfl,rfl⟩ := p
  refine ⟨c,ne,fun a b ha hb t => ?_⟩
  by_cases ab : a = u ∧ b = v
  · exact .inl ab
  by_cases ba : a = v ∧ b = u
  · exact .inr (.inl ba)
  exact .inr (.inr (hc a b (mem_filter.mpr ⟨mem_univ _,fun e => ab (Prod.mk.inj e),
    fun e => ba (Prod.mk.inj e)⟩) ha hb t))

end IntervalLink
