import DimensionGrowth.Space
import Mathlib.Tactic.Linarith

namespace DimensionGrowth

variable {S : Type*} {I : Type*} [MetricSpace S] [LinearOrder I]
variable {r : ℝ} {f : S → I}

/-- Strict descent of the chosen labels, one metric step at a time. -/
def Descent (r : ℝ) (f : S → I) (x : S) (n : ℕ) : Prop :=
  ∃ s : ℕ → S, s 0 = x ∧
    ∀ i, i < n → dist (s i) (s (i+1)) ≤ r ∧ f (s (i+1)) < f (s i)

theorem prepend {x y : S} {n : ℕ} (d : dist x y ≤ r) (lt : f y < f x)
    (h : Descent r f y n) : Descent r f x (n+1) := by
  obtain ⟨s,rfl,hs⟩ := h
  refine ⟨fun i => Nat.casesOn i x s,rfl,?_⟩
  rintro (_|i) hi
  · exact ⟨d,lt⟩
  · exact hs i (by omega)

theorem descent_bound {N : ℕ} {x : S} {n : ℕ} (hr : 0 ≤ r)
    (cap : ∀ a, ∃ g : Fin N → I, ∀ b, dist a b ≤ (↑((N+1)/2 : ℕ) : ℝ)*r →
      f b ∈ Set.range g) (h : Descent r f x n) : n < N := by
  by_contra! hn
  obtain ⟨s,_,hs⟩ := h
  have path (i j : ℕ) (a : i ≤ j) (b : j ≤ N) :
      dist (s i) (s j) ≤ ((j : ℝ) - i)*r := by
    induction j, a using Nat.le_induction with
    | base => simp
    | succ j h ih =>
      have e := (hs j (by omega)).1
      have t := dist_triangle (s i) (s j) (s (j+1))
      push_cast
      linarith [ih (by omega)]
  let m := (N+1)/2
  obtain ⟨g,hg⟩ := cap (s m)
  have labels (i : Fin (N+1)) : f (s i.val) ∈ Set.range g := by
    apply hg
    rcases le_total m i.val with h | h
    · apply (path _ _ h (by omega)).trans
      apply mul_le_mul_of_nonneg_right _ hr
      rw [sub_le_iff_le_add]
      exact_mod_cast (show i.val ≤ m + m by dsimp [m]; omega)
    · rw [dist_comm]
      apply (path _ _ h (by dsimp [m]; omega)).trans
      exact mul_le_mul_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg _)) hr
  choose a ha using labels
  have dec (i j : Fin (N+1)) (h : i < j) : f (s j.val) < f (s i.val) := by
    suffices a : ∀ t, i.val + 1 ≤ t → t ≤ N → f (s t) < f (s i.val) from
      a j (by omega) (by omega)
    intro t h₁
    induction t,h₁ using Nat.le_induction with
    | base => exact fun ht => (hs _ (by omega)).2
    | succ t ht ih => exact fun b => ((hs t (by omega)).2).trans (ih (by omega))
  have inj : Function.Injective a := by
    intro i j e
    have t := (ha i).symm.trans ((congrArg g e).trans (ha j))
    rcases lt_trichotomy i j with lt|eq|gt
    · exact ((dec i j lt).ne t.symm).elim
    · exact eq
    · exact ((dec j i gt).ne t).elim
  have bad := Fintype.card_le_of_injective a inj
  simp at bad

theorem upper {N : ℕ} (hr : 0 ≤ r)
    (cap : ∀ a, ∃ g : Fin N → I, ∀ b, dist a b ≤ (↑((N+1)/2 : ℕ) : ℝ)*r →
      f b ∈ Set.range g)
    {D : ℝ} (diam : ∀ x y, f x = f y → dist x y ≤ D) :
    ∃ c : S → Fin N, BoundedColoring r D c := by
  classical
  have maxlen (x : S) : ∃ n, Descent r f x n ∧ ∀ m, Descent r f x m → m ≤ n := by
    have z : Descent r f x 0 := ⟨fun _ => x,rfl,fun _ hi => by omega⟩
    exact ⟨Nat.findGreatest (Descent r f x) N,
      Nat.findGreatest_spec (Nat.zero_le N) z,
      fun _ hm => Nat.le_findGreatest (descent_bound hr cap hm).le hm⟩
  choose a ha hb using maxlen
  let c : S → Fin N := fun x => ⟨a x,descent_bound hr cap (ha x)⟩
  have step {x y : S} (d : dist x y ≤ r) (lt : f y < f x) : a y < a x :=
    hb x _ (prepend d lt (ha y))
  refine ⟨c,?_⟩
  intro x y h
  apply diam
  induction h with
  | refl => rfl
  | @tail u v _ h ih =>
    apply ih.trans
    have e : a u = a v := congrArg Fin.val h.2
    rcases lt_trichotomy (f u) (f v) with lt|eq|gt
    · exact ((step (by rw [dist_comm]; exact h.1) lt).ne e).elim
    · exact eq
    · exact ((step h.1 gt).ne e.symm).elim

end DimensionGrowth
