import PlaneFit.Fit
import PlaneFit.Gap
import PlaneFit.Denominator

/-!
# Selecting a tolerance without knowing the optimum

At every level one may make fresh choices. A mandatory level succeeds
for all those choices. At the first success, the preceding level, if
any, was therefore not mandatory. No monotonicity of outcomes is needed.
-/

namespace PlaneFit

variable {V : Type*} {D : V → V → ℝ} {a b : V} {X Y : V → ℝ} {β ε : ℝ}

/-- Properties of a successful trial and the earlier failures
needed to control the error of its output. -/
def Selected (D : V → V → ℝ) (a b : V) (β : ℝ) (n : ℕ) (X Y : V → ℝ) : Prop :=
  Trial D a b (β * 2^n) X Y ∧ ∀ j < n, ¬ Required D a b (β * 2^j)

theorem zero_fit (hD : Table D) (hmax : ∀ i j, D i j ≤ ε) :
    Fits D ε (fun _ => 0) (fun _ => 0) := by
  intro i j
  simpa [cdist, abs_of_nonneg (hD.nn i j)] using hmax i j

theorem selection_exists (hD : Table D) (hmax : ∀ i j, D i j ≤ D a b)
    (hβ : 0 < β) {k : ℕ} (hk : D a b ≤ β * 2^k) :
    ∃ n ≤ k, ∃ X Y, Selected D a b β n X Y := by
  classical
  have stop : Required D a b (β * 2^k) := required_of_fit hD hmax
    (by positivity) (zero_fit hD (fun i j => (hmax i j).trans hk))
  have h : ∃ n : ℕ, Required D a b (β * 2^n) := ⟨k, stop⟩
  have hn : Required D a b (β * 2^(Nat.find h)) := Nat.find_spec h
  obtain ⟨X,Y,ht⟩ := hn.passes hD (by positivity)
  exact ⟨Nat.find h, Nat.find_min' h stop, X,Y,ht,fun _ he => Nat.find_min h he⟩

/-- A simultaneous comparison against every placement in the plane. -/
def Competitive (D : V → V → ℝ) (X Y : V → ℝ) : Prop :=
  ∀ (x y : V → ℝ) (ε : ℝ), Fits D ε x y → Fits D (2 * 10^28 * ε) X Y

theorem Selected.competitive {n : ℕ} (sel : Selected D a b β n X Y)
    (hD : Table D) (hmax : ∀ i j, D i j ≤ D a b)
    (hβ : 0 < β) (hlow : ∀ x y ε, Fits D ε x y → β ≤ ε) : Competitive D X Y := by
  intro x y ε hf i j
  apply le_trans (sel.1.sound hD hmax i j)
  have h : β * 2^n ≤ 2 * ε := by
    cases n with
    | zero =>
      rw [pow_zero, mul_one]
      linarith only [hβ, hlow x y ε hf]
    | succ m =>
      have hlt : β * 2^m < ε := by
        by_contra! hle
        exact sel.2 m (Nat.lt_succ_self m)
          (required_of_fit hD hmax (by positivity) (x:=x) (y:=y)
            (fun i j => (hf i j).trans hle))
      rw [pow_succ]
      linarith only [hlt]
  linarith only [h]

theorem exact_competitive (hf : Fits D 0 X Y) : Competitive D X Y := by
  intro x y ε he i j
  exact (hf i j).trans (mul_nonneg (by norm_num) ((abs_nonneg _).trans (he i j)))

end PlaneFit
