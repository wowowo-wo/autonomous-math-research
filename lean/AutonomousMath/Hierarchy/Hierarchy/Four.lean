import Hierarchy.Cost
import Hierarchy.Barrier
import Hierarchy.Giants

/-! A balanced deletion from four labels. The two samples in a pair
may lie outside the remaining graph. -/
namespace Hierarchy
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) (L : V → Finset V) (w c : V → ℝ) {N W : Finset V}

noncomputable def restricted (N : Finset V) (x : V) := if x ∈ N then w x else 0

theorem restrict_sum (N : Finset V) (f : V → ℝ) :
    ∑ x, restricted w N x * f x = ∑ x ∈ N, w x * f x := by
  simp only [restricted, ite_mul, zero_mul, ← sum_filter, filter_mem_eq_inter, univ_inter]

theorem restrict_total (N : Finset V) : ∑ x, restricted w N x = price w N := by
  simpa [price] using restrict_sum w N (fun _ => 1)

omit [Fintype V] in
theorem restrict_pos {x : V} (h : 0 < restricted w N x) : x ∈ N ∧ 0 < w x := by
  by_cases hx : x ∈ N
  · exact ⟨hx, by simpa [restricted,hx] using h⟩
  · simp [restricted, hx] at h

theorem outside_cost {T : Finset V} (s : T ⊆ N)
    (h : 99 * price w N < 100 * price w T) :
    ∑ x, restricted w N x * (if x ∈ T then (0:ℝ) else 1) ≤ (∑ x, restricted w N x) / 100 := by
  rw [restrict_sum, restrict_total]
  have he : ∑ x ∈ N, w x * (if x ∈ T then (0:ℝ) else 1) = price w N - price w T := by
    have hv (x : V) : w x * (if x ∈ T then (0:ℝ) else 1) = if x ∉ T then w x else 0 := by
      by_cases a : x ∈ T <;> simp [a]
    simp only [hv, ← sum_filter]
    rw [show N.filter (fun x => x ∉ T) = N \ T by ext; simp]
    exact sum_sdiff_eq_sub s
  rw [he]
  linarith only [h]

/-- A cheap deletion leaving only components of small mass. -/
theorem four_cut (hw : ∀ i, 0 ≤ w i) (hc : ∀ i, 0 ≤ c i)
    (hm : 0 < price w N) (h : Together G N) (cov : Covers G L w N)
    (s : W ⊆ N) (hl : Light G w W (price w N / 24)) (hs : Stable G L w c N W) :
    ∃ y ∈ N, ∃ z ∈ N, Light G w (N \ barrier G L N y z) (price w N * (99 / 100 : ℝ)) ∧
      price w N * price c (barrier G L N y z) ≤ 64 * (mass G L w c N - mass G L w c W) := by
  let b := restricted w N
  let R := barrier G L N
  let D := mass G L w c N - mass G L w c W
  let fee := fun y z => price c (cut G L N W y z)
  let conflict (y z : V) := ¬Disjoint (cell G W y) (cell G W z)
  let good (y z : V) := Disjoint (cell G W y) (cell G W z) ∧ price w N * fee y z ≤ 64 * D
  have ht : ∑ x, b x = price w N := restrict_total w N
  have hb (i) : 0 ≤ b i := by unfold b restricted; split <;> simp [hw]
  have hpos : 0 < ∑ x, b x := ht.symm ▸ hm
  have he (x y) : good x y ↔ ¬conflict x y ∧ (∑ i,b i) * fee x y ≤ 64 * D := by
    simp only [good, conflict, not_not, ht]
  have symm {x y} (g : good x y) : good y x := by
    refine ⟨g.1.symm,?_⟩
    change price w N * price c (cut G L N W y x) ≤ _
    rw [cut_comm]
    exact g.2
  have bad : (∑ x, b x * ∑ y, b y * (if conflict x y then (1:ℝ) else 0)) ≤
      (∑ x, b x)^2 / 24 := by
    simp only [b, restrict_sum, restrict_total]
    exact conflict_cost G w hw hl
  have cost : (∑ x, b x * ∑ y, b y * fee x y) ≤ 4 * (∑ x,b x) * D := by
    simp only [b, restrict_sum, restrict_total]
    exact cut_cost G L w c hs s hw hc
  have pairs := pair_failure_bound b conflict fee good hb hpos
    (sub_nonneg.mpr (mass_mono G L w c hw hc s))
    (fun _ _ => price_nn hc _) he (by
      convert bad using 1
      refine sum_congr rfl fun i _ => congrArg (b i * ·) (sum_congr rfl fun j _ => ?_)
      by_cases hh : conflict i j <;> simp [hh]) cost
  by_contra fail
  have large (S : Finset V) : ∃ T, (∃ a b, R a b = S ∧ a ∈ N ∧ b ∈ N ∧ good a b) →
      Piece G (N \ S) T ∧ 99 * price w N < 100 * price w T := by
    by_cases cheap : ∃ a b, R a b = S ∧ a ∈ N ∧ b ∈ N ∧ good a b
    · have heavy : ¬ Light G w (N \ S) (price w N * (99 / 100 : ℝ)) := by
        intro light
        apply fail
        obtain ⟨a,b',rfl,ha,hb',g⟩ := cheap
        exact ⟨a,ha,b',hb',light,(mul_le_mul_of_nonneg_left
          (price_mono hc (barrier_bound G L h s ha hb' g.1)) hm.le).trans g.2⟩
      unfold Light at heavy
      push Not at heavy
      obtain ⟨T,u,big⟩ := heavy
      exact ⟨T, fun _ => ⟨u,by linarith only [big]⟩⟩
    · exact ⟨∅,fun a => (cheap a).elim⟩
  choose A hA using large
  let C := fun x y => A (R x y)
  have cs (x y) : C x y = C y x := congrArg A (barrier_comm G L N x y)
  let inside (x y z : V) := z ∈ C x y
  have sym3 {x y z} (_ : good x y) (a : inside x y z) : inside y x z := by
    change z ∈ C y x
    rwa [cs y x]
  have triples (x y) (g : good x y) (hx : 0 < b x) (hy : 0 < b y) :
      (∑ z,b z * (if inside x y z then (0:ℝ) else 1)) ≤ (∑ z,b z) / 100 := by
    obtain ⟨p,q⟩ := hA (R x y) ⟨x,y,rfl,(restrict_pos w hx).1,(restrict_pos w hy).1,g⟩
    exact outside_cost w (p.sub.trans sdiff_subset) q
  obtain ⟨r,hr,hg,hi⟩ := four_samples b good inside hb hpos symm sym3 pairs (by
    intro x y g hx hy
    convert triples x y g hx hy using 1
    refine sum_congr rfl fun z _ => ?_
    by_cases hh : inside x y z <;> simp [hh])
  have mem (i) := restrict_pos w (hr i)
  exact four_blocked G N w r L R C hw hm
    (fun _ _ _ => barrier_comm _ _ _ _ _) (fun _ _ _ => cs _ _)
    (fun i j ij => (hA _ ⟨_,_,rfl,(mem i).1,(mem j).1,hg i j ij⟩).1)
    (fun i j ij => (hA _ ⟨_,_,rfl,(mem i).1,(mem j).1,hg i j ij⟩).2)
    (fun _ _ _ => barrier_covers G L N _ _)
    (fun i j _ => cov _ (mem i).1 (mem i).2 _ (mem j).1 (mem j).2)
    (fun _ _ _ => barrier_link G L N _ _)
    hi

end Hierarchy
