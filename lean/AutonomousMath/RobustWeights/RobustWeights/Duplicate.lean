import RobustWeights.Compare
import RobustWeights.Window
import RobustWeights.Stop

/-! # Exact duplication outside a label's neighborhood -/

namespace RobustWeights
open intervalIntegral

variable {X Y : Type*} {d : X → X → ℝ} {e : Y → Y → ℝ}
    {a B C T U : ℝ} {f : X → Y}

/-- The stopping time is invariant under an exact pullback of the distances. -/
theorem Stop.pull_eq (s : Stop d a T) (r : Stop e a U) (sur : Function.Surjective f)
    (dist : ∀ x y, d x y = e (f x) (f y)) : T = U := by
  obtain ⟨g,hg⟩ := sur.hasRightInverse
  have ht := s.move r f (h := 0) (by intro x y; simp [dist])
  have hu := r.move s g (h := 0) (by intro x y; simp [dist, hg x, hg y])
  exact le_antisymm (by simpa using hu) (by simpa using ht)

variable [Fintype X] [Fintype Y]

/-- If every label within distance strictly less than the budget has a
unique preimage, duplication leaves the focal label's share unchanged. -/
theorem duplicate (m : Metric d) (p : Metric e) (sur : Function.Surjective f)
    (dist : ∀ x y, d x y = e (f x) (f y))
    (u : Window d a B T) (v : Window e a C U) (s : Stop d a T) (r : Stop e a U)
    (x : X) (inj : ∀ z z', e (f x) (f z) < a → f z = f z' → z = z') :
    share d a B T x = share e a C U (f x) := by
  let : Nonempty X := ⟨x⟩
  let : Nonempty Y := ⟨f x⟩
  have tu := s.pull_eq r sur dist
  subst U
  have area (t : ℝ) (ht : 0 ≤ t) : mass d t = mass e t :=
    mass_eq_map m p sur (link_pull p sur dist ht)
  have bc : B = C := by
    have b := u.close v m p (h := 0) (by simp)
      (fun t ht => by simpa using (area t ht).le)
      (fun t ht => by simpa using (area t ht).ge)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp b)
  subst C
  have eq (t : ℝ) (ht : t ∈ Set.Ioo B T) : part d x t = part e (f x) t := by
    have nn := u.bottom.trans ht.1.le
    apply part_eq_map sur (link_pull p sur dist nn)
    intro z hz z' _ he
    have small := r.2 t ht.2 (f x) (f z) hz
    exact inj z z' (by linarith) he
  unfold share
  congr 1
  exact le_antisymm
    (integral_mono_on_of_le_Ioo u.width.le (part_int _ _ _ _) (part_int _ _ _ _)
      fun t ht => (eq t ht).le)
    (integral_mono_on_of_le_Ioo u.width.le (part_int _ _ _ _) (part_int _ _ _ _)
      fun t ht => (eq t ht).ge)

end RobustWeights
