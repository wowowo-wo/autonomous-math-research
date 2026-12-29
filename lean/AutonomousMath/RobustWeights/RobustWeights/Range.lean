import RobustWeights.Expansion

/-! # Endpoints of the interval after insertion -/


namespace RobustWeights
noncomputable section
open Finset Equiv

open scoped Classical
variable {X Y : Type*} {d : X → X → ℝ} {e : Y → Y → ℝ}
    {a B C T U h t : ℝ} {f : Y → X} {r : X → Y} {y : Y}
open intervalIntegral
namespace Expansion
variable [Fintype X] [Fintype Y] (b : Expansion d e f r y a h)
include b

theorem lower (s : Stop d a U) (v : Stop e a T) (u : Window d a C U)
    (w : Window e a B T) : B - C ≤ 2*h := by
  let : Nonempty X := ⟨f y⟩
  let : Nonempty Y := ⟨y⟩
  obtain ⟨t,l⟩ := b.ends s v
  have top : |T - U| ≤ 2*h := abs_le.mpr ⟨by linarith [b.nn],by linarith⟩
  apply le_trans (le_abs_self _)
  refine w.close u b.old b.big top ?_ ?_
  · intro z _
    refine mass_le_map b.big b.old (Function.LeftInverse.surjective b.keep) ?_
    intro i j g
    exact g.map fun i j ij => by linarith [(abs_le.mp (b.project i j)).1]
  · intro z hz
    exact (b.counts (by linarith [b.nn] : h ≤ z+2*h)).trans
      (sum_le_sum fun i _ => decreasing e i (by linarith [b.nn] : z ≤ z+2*h))

theorem upper (s : Stop d a U) (v : Stop e a T) (u : Window d a C U)
    (w : Window e a B T) : C ≤ max B h := by
  let : Nonempty Y := ⟨y⟩
  by_contra! bad
  have cmp : (∫ t in C..U, mass d t) ≤ ∫ t in C..U, mass e t :=
    integral_mono_on u.width.le (mass_int b.big _ _) (mass_int b.old _ _)
      fun t ht => b.counts (((le_max_right _ _).trans bad.le).trans ht.1)
  have join := integral_add_adjacent_intervals (mass_int b.old C U) (mass_int b.old U T)
  have tail : 0 ≤ ∫ t in U..T, mass e t :=
    integral_nonneg (b.ends s v).1 fun _ _ => zero_le_one.trans (mass_one b.old _)
  have q := mass_strict b.old T ((le_max_left _ _).trans_lt bad)
  dsimp only at q
  linarith [w.amount,u.amount]

omit [Fintype X] [Fintype Y] in
theorem one_center (s : Stop d a U) (v : Stop e a T)
    (same : ∀ i j, i ≠ f (r i) → j ≠ f (r j) → r i = r j) :
    T ≤ U+h ∨ a ≤ U+2*h := by
  have proj (i j : X) (q : i = f (r i) ∨ j = f (r j)) :
      |d i j - e (r i) (r j)| ≤ h := by
    rw [← b.iso, abs_le]
    have m := b.big
    rcases q with q|q
    · rw [← q]
      constructor <;> linarith [m.tri i j (f (r j)),m.tri i (f (r j)) j,
        m.symm j (f (r j)),b.close j]
    · rw [← q]
      constructor <;> linarith [m.tri (f (r i)) i j,m.tri i (f (r i)) j,
        m.symm i (f (r i)),b.close i]
  obtain ⟨i,j,l,g⟩ := s.1
  by_cases q : i = f (r i) ∨ j = f (r j)
  · left
    refine v.le (l.map (f := r) ?_) (by linarith [(abs_le.mp (proj i j q)).2])
    intro x z w
    by_cases p : x = f (r x) ∨ z = f (r z)
    · linarith [(abs_le.mp (proj x z p)).1]
    push Not at p
    rw [same x z p.1 p.2,b.old.diag]
    linarith [b.nn,b.big.nn x z]
  push Not at q
  have short := (abs_le.mp (b.project i j)).2
  rw [same i j q.1 q.2,b.old.diag] at short
  exact Or.inr (by linarith)
end Expansion

end
end RobustWeights
