import Exactness.Global

namespace Exactness
open Classical Finset
noncomputable section

variable {X Y : Type}

def Row.push (p : Row X) (u : X → Y) : Row Y where
  weight y := ∑' x : ↥(u ⁻¹' {y}), p.weight x
  pos _ := tsum_nonneg fun _ => p.pos _
  total := p.total.tsum_fiberwise u

theorem Row.push_zero (p : Row X) (u : X → Y) (y : Y)
    (h : ∀ x, u x = y → p.weight x = 0) : (p.push u).weight y = 0 := by
  refine (tsum_congr (g := fun _ => (0 : ℝ)) ?_).trans tsum_zero
  exact fun x => h x.val x.property

theorem Row.push_mass (p : Row X) (u : X → Y) (A : Set Y) :
    (p.push u).charge.mass A = p.charge.mass (u ⁻¹' A) := by
  change ∑' y, A.indicator (p.push u).weight y =
    ∑' x, (u ⁻¹' A).indicator p.weight x
  rw [← ((p.total.summable.indicator (u ⁻¹' A)).hasSum.tsum_fiberwise u).tsum_eq]
  apply tsum_congr
  intro y
  by_cases hy : y ∈ A
  · rw [Set.indicator_of_mem hy]
    apply tsum_congr
    intro x
    have e : u x.val = y := x.property
    exact (Set.indicator_of_mem (show x.val ∈ u ⁻¹' A from by rw [Set.mem_preimage,e]; exact hy) _).symm
  · rw [Set.indicator_of_notMem hy]
    symm
    refine (tsum_congr (g := fun _ => (0 : ℝ)) ?_).trans tsum_zero
    intro x
    have e : u x.val = y := x.property
    exact Set.indicator_of_notMem (show x.val ∉ u ⁻¹' A from by rw [Set.mem_preimage,e]; exact hy) _

theorem Close.push {p q : Row X} {δ : ℝ} (h : Close p q δ) (u : X → Y) :
    Close (p.push u) (q.push u) δ := by
  intro J
  rw [← Row.finite_mass,← Row.finite_mass,Row.push_mass,Row.push_mass]
  exact h.all _

theorem finite_kernel [MetricSpace X] {R S ε : ℝ} (h : Kernel X R S ε) :
    Tests X R (2*S) ε := by
  obtain ⟨p,sp,b⟩ := h
  intro F
  by_cases ne : F.Nonempty
  · choose u mem near using fun z : X => F.exists_min_image (dist z) ne
    refine ⟨fun x => (p x).push u,?_,fun x _ y _ hxy => (b x y hxy).push u⟩
    intro x hx y hy
    apply Row.push_zero
    intro z hz
    subst y
    rcases hy with outside|far
    · exact (outside (mem z)).elim
    apply sp
    linarith [near z x hx,dist_triangle x z (u z),dist_comm x z]
  exact ⟨p,fun x hx => (ne ⟨x,hx⟩).elim,fun x hx => (ne ⟨x,hx⟩).elim⟩

end
end Exactness
