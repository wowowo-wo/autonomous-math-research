import Rips.Realized
import Mathlib.Analysis.Real.Sqrt

namespace Rips
open Finset Classical
noncomputable section

variable (X : Type) [Fintype X] [MetricSpace X]

def vr (t : ℝ) : Finset (Finset X) :=
  univ.filter fun s => s.Nonempty ∧ ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ t

def intrinsic (t : ℝ) : Finset (Finset X) :=
  univ.filter fun s => s.Nonempty ∧ ∃ x : X, ∀ y ∈ s, dist y x ≤ t

theorem vr_sub (t : ℝ) : vr X t ⊆ intrinsic X t := by
  intro s hs
  obtain ⟨hne,h⟩ := (mem_filter.mp hs).2
  obtain ⟨x,hx⟩ := hne
  exact mem_filter.mpr ⟨mem_univ _,⟨x,hx⟩,x,fun y hy => h y hy x hx⟩

def interleaves {Y : Type} (A H : ℝ → Finset (Finset Y)) (c : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → A t ⊆ H (c*t) ∧ H t ⊆ A (c*t)

def factor (n : ℕ) : ℝ := Real.sqrt (2*(2*(8192*(Nat.clog 2 (4*n):ℝ))+2))

structure Approximation (K H : ℝ → Finset (Finset X)) (S : Finset (Finset X)) (c : ℝ) : Prop where
  one : 1 ≤ c
  small : ∀ t, Complex (K t)
  large : ∀ t, Complex (H t)
  inc : Monotone K
  grow : Monotone H
  sub : ∀ t, K t ⊆ H t
  total : ∀ t, K t ⊆ S
  bound : S.card ≤ 104*Fintype.card X
  inclusion : ∀ t, ∃ e : ContinuousMap.HomotopyEquiv (↥(Space (K t))) (↥(Space (H t))),
    ∀ w, (e.toFun w).val = w.val
  retract : ∀ t, ∃ p, Retracts (K t) (H t) p
  rips : interleaves (vr X) H c
  cech : interleaves (intrinsic X) H c

theorem approximation [Nonempty X] :
    ∃ K H S, Approximation X K H S (factor (Fintype.card X)) := by
  obtain ⟨m,_,r,pos,grow,first⟩ := events X
  let Q := Nat.clog 2 (4*Fintype.card X)
  have hq : 1 ≤ Q := Nat.clog_pos (by norm_num) (by have := Fintype.card_pos (α := X); omega)
  have hn := Nat.le_pow_clog (by norm_num : 1 < 2) (4*Fintype.card X)
  have aux : ∃ π : Fin m → X → X, Good Q π r := by
    let ord := LinearOrder.lift' (Fintype.equivFin X) (Fintype.equivFin X).injective
    exact linear pos grow first hq hn
  obtain ⟨π,h⟩ := aux
  have strict := event_mono pos grow
  let D : ℝ := 8192*Q
  have hd : 0 ≤ D := by unfold D; positivity
  let c := factor (Fintype.card X)
  have eq : c^2 = 2*(2*D+2) := Real.sq_sqrt (by positivity)
  have cn : 0 ≤ c := Real.sqrt_nonneg _
  have one : 1 ≤ c := by nlinarith
  have cp : 0 < c := by linarith
  let u := fun t : ℝ => 2*t/c
  have mono : Monotone u := fun _ _ hst => div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hst (by norm_num)) cn
  have ret := fun t => retracts h pos strict (u t)
  have lower : ∀ t : ℝ, intrinsic X t ⊆ Hull π r (u (c*t)) := by
    intro t s hs
    obtain ⟨ne,a⟩ := (mem_filter.mp hs).2
    apply hull_lower π r _ pos strict first s ne
    rw [show u (c*t)/2 = t from by unfold u; field_simp]
    exact a
  have upper : ∀ t : ℝ, 0 ≤ t → Hull π r (u t) ⊆ vr X (c*t) := by
    intro t ht s hs
    refine mem_filter.mpr ⟨mem_univ _, (ret t).large.nonempty _ hs,?_⟩
    have scale : (2*D+2)*u t = c*t := by
      unfold u
      field_simp
      nlinarith only [congrArg (fun a : ℝ => a*t) eq]
    rw [← scale]
    exact hull_upper π r _ (by unfold u; positivity) D hd h.diam s hs
  exact ⟨fun t => F π r (u t),fun t => Hull π r (u t),full π r,one,
    fun t => (ret t).small,fun t => (ret t).large,F_mono.comp mono,
    fun _ _ hst => Hull_mono h.late pos strict _ _ (mono hst),
    fun t => (ret t).sub,fun t => F_subset_full π r (u t),h.size,
    fun t => ⟨realize (ret t),fun _ => rfl⟩,fun t => ⟨_,ret t⟩,
    fun t ht => ⟨(vr_sub X t).trans (lower t),upper t ht⟩,
    fun t ht => ⟨lower t,(upper t ht).trans (vr_sub X _)⟩⟩

end
end Rips
