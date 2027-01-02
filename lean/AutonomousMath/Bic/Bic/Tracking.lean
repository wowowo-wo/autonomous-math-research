import Bic.RankGap
import Mathlib.Topology.MetricSpace.Pseudo.Constructions

/-! # Comparing straight paths in rank at most two -/
noncomputable section
open Set
namespace Bic.Rank
variable {X : Type*} [PseudoMetricSpace X] {L δ : ℝ} {a b : ℝ → X}

theorem gap_cont (ha : TestPath a L) (hb : TestPath b L) :
    ContinuousOn (gap a b L) (Icc 0 L) := by
  have h : ContinuousOn (fun t => dist (a t) (b t)) (Icc 0 L) :=
    continuous_dist.comp_continuousOn (ha.cont.prodMk hb.cont)
  unfold gap chord
  exact (h.sub (continuousOn_const.add
    (continuousOn_id.mul continuousOn_const))).div_const _

lemma chord_nn (a b : ℝ → X) (hL : 0 < L) {u : ℝ} (hu : u ∈ Icc 0 L) :
    0 ≤ chord (fun t => dist (a t) (b t)) L u := by
  unfold chord
  rw [show dist (a 0) (b 0) + u * ((dist (a L) (b L) - dist (a 0) (b 0)) / L) =
    ((L-u)*dist (a 0) (b 0) + u*dist (a L) (b L))/L by field_simp; ring]
  exact div_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hu.2) dist_nonneg)
    (mul_nonneg hu.1 dist_nonneg)) hL.le

lemma joint_bound (ha : TestPath a L) (hb : TestPath b L)
    {s t : ℝ} (hs : s ∈ Icc 0 L) (ht : t ∈ Icc 0 L) :
    dist (a s) (b s) ≤ dist (a t) (b t) + 2 * |s-t| := by
  have h := hb.speed s hs t ht
  rw [dist_comm] at h
  linarith only [dist_triangle4 (a s) (a t) (b t) (b s), ha.speed s hs t ht, h]

lemma gap_tent (hL : 0 < L) (ha : TestPath a L) (hb : TestPath b L)
    (u : ℝ) (hu : u ∈ Icc 0 L) :
    gap a b L u ≤ 2*u ∧ gap a b L u ≤ 2*(L-u) := by
  have h₀ : (0:ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have h₁ : L ∈ Icc (0:ℝ) L := ⟨hL.le, le_rfl⟩
  have h := joint_bound ha hb h₀ h₁
  have h' := joint_bound ha hb h₁ h₀
  have f := joint_bound ha hb hu h₀
  have g := joint_bound ha hb hu h₁
  rw [zero_sub, abs_neg, abs_of_pos hL] at h
  rw [sub_zero, abs_of_pos hL] at h'
  rw [sub_zero, abs_of_nonneg hu.1] at f
  rw [abs_of_nonpos (sub_nonpos.mpr hu.2)] at g
  unfold gap chord
  set c := (dist (a L) (b L) - dist (a 0) (b 0))/L
  have hc : -2 ≤ c := (le_div_iff₀ hL).mpr (by linarith)
  have hc' : c ≤ 2 := (div_le_iff₀ hL).mpr (by linarith)
  have he : c * L = dist (a L) (b L) - dist (a 0) (b 0) :=
    div_mul_cancel₀ _ hL.ne'
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hc hu.1, f]
  · linarith only [mul_le_mul_of_nonneg_left hc' (sub_nonneg.mpr hu.2), g, he]

lemma gap_local (h : JL X 3 δ) (hd : 0 ≤ δ) (hL : 0 < L)
    (ha : TestPath a L) (hb : TestPath b L)
    (u r : ℝ) (hu : 0 ≤ u-r) (hv : u+r ≤ L) (hr : 0 < r)
    (hf : 8*r ≤ gap a b L u) :
    2*gap a b L u - gap a b L (u-r) - gap a b L (u+r) ≤ 16*δ := by
  have hm : u ∈ Icc 0 L := ⟨by linarith, by linarith⟩
  have hs (p : ℝ → X) (hp : TestPath p L) :
      dist (p (u-r)) (p u) ≤ r ∧ dist (p (u+r)) (p u) ≤ r := by
    constructor
    · exact (hp.speed _ ⟨hu, by linarith⟩ _ hm).trans_eq (by
        rw [show u-r-u = -r by ring, abs_neg, abs_of_pos hr])
    · exact (hp.speed _ ⟨by linarith, hv⟩ _ hm).trans_eq (by
        rw [show u+r-u = r by ring, abs_of_pos hr])
  have hl : 8*r ≤ dist (a u) (b u) := by
    unfold gap at hf
    linarith only [hf, chord_nn a b hL hm, hr]
  have hsix := six_point h hd _ _ _ _ _ _ hr hl (hs a ha).1 (hs a ha).2
    (hs b hb).1 (hs b hb).2 (ha.mid u r hu hv hr) (fun z => by
      rw [dist_comm z, dist_comm z, dist_comm z]
      exact hb.mid u r hu hv hr z)
  unfold gap chord
  linarith only [hsix, hd]

theorem rank_two_tracking (h : JL X 3 δ) (hd : 0 ≤ δ) (hL : 0 < L)
    (ha : TestPath a L) (hb : TestPath b L)
    (t : ℝ) (ht : t ∈ Icc 0 L) :
    (dist (a t) (b t) - chord (fun u => dist (a u) (b u)) L t)^3 ≤
      524288 * δ * (min t (L-t))^2 := by
  have hc := gap_cont ha hb
  have hb' := gap_tent hL ha hb
  have hl := gap_local h hd hL ha hb
  rcases le_total t (L-t) with hut | hut
  · rw [min_eq_left hut]
    have hu := barrier hL hd hc hb' hl t ht
    unfold gap at hu
    linarith only [hu]
  · rw [min_eq_right hut]
    have hrev (v : ℝ) (hv : v ∈ Icc 0 L) : L-v ∈ Icc 0 L :=
      ⟨sub_nonneg.mpr hv.2, sub_le_self _ hv.1⟩
    have hu : gap a b L (L-(L-t)) ^ 3 ≤ 65536 * δ * (L-t)^2 := by
      refine barrier (F := fun u => gap a b L (L-u)) hL hd
        (hc.comp (continuousOn_const.sub continuousOn_id) (fun _ hv => hrev _ hv))
        ?_ ?_ (L-t) (hrev t ht)
      · intro v hv
        obtain ⟨h₀,h₁⟩ := hb' _ (hrev v hv)
        exact ⟨by linarith only [h₁], h₀⟩
      · intro v r h₀ h₁ hr hvr
        have hw := hl (L-v) r (by linarith) (by linarith) hr hvr
        rw [show L-(v-r) = L-v+r by ring, show L-(v+r) = L-v-r by ring]
        linarith only [hw]
    rw [sub_sub_cancel] at hu
    unfold gap at hu
    linarith only [hu]

end Bic.Rank
