import DimensionGrowth.Space
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith

/-! Finite-coordinate reduction of locally finite palettes. -/

namespace DimensionGrowth

open Cardinal

universe u

noncomputable def iterPow (κ : Cardinal.{u}) : ℕ → Cardinal.{u}
  | 0 => κ
  | n+1 => 2 ^ iterPow κ n

theorem iterPow_infinite (κ : Cardinal.{u}) (hk : ℵ₀ ≤ κ) (n : ℕ) :
    ℵ₀ ≤ iterPow κ n := by
  induction n with
  | zero => exact hk
  | succ n ih => exact ih.trans (Cardinal.cantor (iterPow κ n)).le

/-- To distinguish the central label from each other visible label,
one coordinate per other label suffices. The code stores the chosen
coordinates and the subset on which the central label has value one. -/
theorem reduce_step {X A : Type u} [MetricSpace X] (μ : Cardinal.{u})
    (hm : ℵ₀ ≤ μ) {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t)
    (f : X → A) (hA : #A ≤ 2 ^ μ)
    (hf : ∀ x, (f '' Metric.closedBall x (t+r)).Finite) :
    ∃ g : X → μ.out,
      (∀ x, (g '' Metric.closedBall x t).Finite) ∧
      ∀ x y, dist x y ≤ r → g x = g y → f x = f y := by
  classical
  let : Infinite μ.out := Cardinal.aleph0_le_mk_iff.mp (by
    rw [Cardinal.mk_out]
    exact hm)
  have emb : #A ≤ #(Set μ.out) := by
    rw [Cardinal.mk_set, Cardinal.mk_out]
    exact hA
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp emb
  have small : #(Finset μ.out × Finset μ.out) ≤ #μ.out := by
    simp only [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mk_finset_of_infinite,
      Cardinal.mk_out, Cardinal.mul_eq_self hm, le_refl]
  obtain ⟨pack⟩ := (Cardinal.le_def _ _).mp small
  have witness (a b : A) :
      ∃ i : μ.out, (i ∈ e a ↔ i ∈ e b) → a = b := by
    by_cases h : a = b
    · obtain ⟨i⟩ := (inferInstance : Nonempty μ.out)
      exact ⟨i, fun _ => h⟩
    · by_contra hn
      apply h
      apply e.injective
      apply Set.ext
      intro i
      by_contra hne
      exact hn ⟨i, fun he => (hne he).elim⟩
  choose coord sep using witness
  let J (a : A) (F : Set A) : Finset μ.out :=
    if h : F.Finite then (h.image (coord a)).toFinset else ∅
  let code (a : A) (F : Set A) : Finset μ.out × Finset μ.out :=
    (J a F, (J a F).filter (fun i => i ∈ e a))
  let localSet (x : X) := f '' Metric.closedBall x r
  have finiteLocal (x : X) : (localSet x).Finite :=
    (hf x).subset (Set.image_mono (Metric.closedBall_subset_closedBall (by linarith)))
  let g (x : X) := pack (code (f x) (localSet x))
  refine ⟨g, ?_, ?_⟩
  · intro x
    let H := f '' Metric.closedBall x (t+r)
    have hH : H.Finite := hf x
    let vals (a : A) : Set μ.out :=
      (fun F => pack (code a F)) '' (𝒫 H)
    have fin : (⋃ a ∈ H, vals a).Finite :=
      hH.biUnion (fun a _ => hH.powerset.image (fun F => pack (code a F)))
    apply fin.subset
    rintro _ ⟨y, hy, rfl⟩
    have dy : dist y x ≤ t := hy
    have fy : f y ∈ H := ⟨y, show dist y x ≤ t+r by linarith, rfl⟩
    have sub : localSet y ⊆ H := by
      rintro _ ⟨z, hz, rfl⟩
      have dz : dist z y ≤ r := hz
      exact ⟨z, show dist z x ≤ t+r by linarith [dist_triangle z y x], rfl⟩
    exact Set.mem_iUnion.mpr ⟨f y, Set.mem_iUnion.mpr
      ⟨fy, show g y ∈ vals (f y) from ⟨localSet y, sub, rfl⟩⟩⟩
  · intro x y d eq
    have hc : code (f x) (localSet x) = code (f y) (localSet y) := pack.injective eq
    have he : J (f x) (localSet x) = J (f y) (localSet y) := congrArg Prod.fst hc
    let i := coord (f x) (f y)
    have ix : i ∈ J (f x) (localSet x) := by
      have fy : f y ∈ localSet x := ⟨y, Metric.mem_closedBall'.mpr d, rfl⟩
      dsimp only [J]
      split
      · rw [Set.Finite.mem_toFinset]
        exact ⟨f y, fy, rfl⟩
      · exact absurd (finiteLocal x) (by assumption)
    have iy : i ∈ J (f y) (localSet y) := he ▸ ix
    have hs : (J (f x) (localSet x)).filter (fun j => j ∈ e (f x)) =
        (J (f y) (localSet y)).filter (fun j => j ∈ e (f y)) := congrArg Prod.snd hc
    apply sep (f x) (f y)
    change i ∈ e (f x) ↔ i ∈ e (f y)
    constructor
    · intro hx
      have m : i ∈ (J (f x) (localSet x)).filter (fun j => j ∈ e (f x)) :=
        Finset.mem_filter.mpr ⟨ix, hx⟩
      rw [hs] at m
      exact (Finset.mem_filter.mp m).2
    · intro hy
      have m : i ∈ (J (f y) (localSet y)).filter (fun j => j ∈ e (f y)) :=
        Finset.mem_filter.mpr ⟨iy, hy⟩
      rw [← hs] at m
      exact (Finset.mem_filter.mp m).2

theorem reduce_iter {X A : Type u} [MetricSpace X] (κ : Cardinal.{u})
    (hk : ℵ₀ ≤ κ) (n : ℕ) {r : ℝ} (hr : 0 < r)
    (f : X → A) (hA : #A ≤ iterPow κ n)
    (hf : ∀ x, (f '' Metric.closedBall x (((n : ℝ)+1)*r)).Finite) :
    ∃ g : X → κ.out, ∀ x y, dist x y ≤ r → g x = g y → f x = f y := by
  induction n generalizing A with
  | zero =>
    have h : #A ≤ #κ.out := by
      rw [Cardinal.mk_out]
      exact hA
    obtain ⟨e⟩ := (Cardinal.le_def _ _).mp h
    exact ⟨fun x => e (f x), fun _ _ _ he => e.injective he⟩
  | succ n ih =>
    let t := ((n : ℝ)+1)*r
    have ht : 0 ≤ t :=
      mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) hr.le
    have hs : (↑(n+1 : ℕ) + 1 : ℝ)*r = t+r := by
      dsimp only [t]
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    have fin (x : X) : (f '' Metric.closedBall x (t+r)).Finite := by
      rw [← hs]
      exact hf x
    obtain ⟨v, hv, step⟩ :=
      reduce_step (iterPow κ n) (iterPow_infinite κ hk n) hr ht f hA fin
    obtain ⟨g, hg⟩ := ih v (Cardinal.mk_out _).le hv
    exact ⟨g, fun x y d he => step x y d (hg x y d he)⟩

end DimensionGrowth
