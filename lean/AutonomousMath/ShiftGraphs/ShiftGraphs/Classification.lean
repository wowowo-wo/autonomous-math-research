import ShiftGraphs.Family
import ShiftGraphs.Refine

/-! # The dimension dichotomy -/
namespace ShiftGraphs
attribute [local instance] Base.finite Base.order
variable {X : ℕ → Base}

/-- One large multiple of each fixed gap suffices for the transfer. -/
theorem small_gap {A : Type} [LinearOrder A] {D : A → A → Prop}
    {k s n q : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s) {t : ℕ}
    (hn : (logstar q + t + 2*s + 6) * (2*s) ≤ n)
    (h : Proper D (k*(2*s)) (tower (n / (k*(2*s)) + logstar q + t))) :
    Proper D k (tower (n / s)) := by
  apply (refine_power hk (by omega) h).palette
  apply le_tower_iff.mpr
  apply lsmul.trans
  have e : n / (k*(2*s)) ≤ n / (2*s) :=
    Nat.div_le_div_left (Nat.le_mul_of_pos_left _ hk) (by omega)
  have eq : n / (2*s) + n / (2*s) ≤ n / s := by
    apply (Nat.le_div_iff_mul_le hs).mpr
    rw [← Nat.two_mul, Nat.mul_assoc, Nat.mul_left_comm 2]
    exact Nat.div_mul_le_self _ _
  have ep := (Nat.le_div_iff_mul_le (show 0 < 2*s by omega)).mpr hn
  have u := lsmul (x := tower (n/(k*(2*s)) + logstar q + t)) (y := 2*s)
  rw [logstar_tower] at u
  have f := logstar_le (2*s)
  omega

theorem sublinear_of_palettes (g : Growing X) (h : AtEachScale X) :
    Sublinear X := by
  intro k hk s hs
  let j := k*(2*s)
  have hj : 1 ≤ j := Nat.mul_pos hk (by omega)
  obtain ⟨q,C,hq⟩ := h j hj
  obtain ⟨I, hI⟩ := g (20*(j+1)*(C+j)+1 + (logstar q + (10*j+20) + 2*s + 6) * (2*s))
  refine ⟨I, fun i hi => ?_⟩
  have := hI i hi
  have p := lower_log (by omega : 20*(j+1)*(C+j) < (X i).n) hj le_rfl (hq i)
  rw [Nat.add_assoc (_ + logstar q)] at p
  exact small_gap (t := 10*j+20) (q := q) hk hs (by omega) p

theorem classification (g : Growing X) :
    (AsdimLE X 1 ↔ AtEachScale X) ∧ (AtEachScale X ↔ Sublinear X) :=
  ⟨⟨at_each_scale, fun h => two_of_sublinear g (sublinear_of_palettes g h)⟩,
   ⟨sublinear_of_palettes g, fun h => at_each_scale (two_of_sublinear g h)⟩⟩

theorem dichotomy (g : Growing X) :
    AsdimLE X 1 ∨ ∀ d : ℕ, ¬AsdimLE X d := by
  by_cases h : AtEachScale X
  · exact Or.inl ((classification g).1.mpr h)
  · exact Or.inr fun _ hh => h (at_each_scale hh)

end ShiftGraphs
