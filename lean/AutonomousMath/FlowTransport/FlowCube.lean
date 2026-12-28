import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity


/-!
# Annuli, grid scales and smoothing for finite transport

The annulus argument works in any metric space. The inner and outer
inequalities are imposed on each pair of points, so the definition does
not need a convention for the distance to the empty set. In particular
the outside condition is vacuous for the full prescribed set.
-/

set_option autoImplicit false
namespace FlowCube

section Annuli

variable {X : Type*} [MetricSpace X]

/-- One cluster and its representative, with the point z in its annulus. -/
structure Annulus (P : Set X) (η : ℝ) (U : Set X) (p z : X) : Prop where
  subset : U ⊆ P
  center : p ∈ U
  inner : ∀ u ∈ U, ∀ v ∈ U, 4 * dist u v ≤ dist z p
  outer : ∀ u ∈ U, ∀ v ∈ P, v ∉ U → 16 * dist z p ≤ η * dist u v

variable {P U V : Set X} {η : ℝ} {p q z w : X}

private lemma outer_le (h : Annulus P η U p z) (hη : η ≤ 1)
    {u v : X} (hu : u ∈ U) (hv : v ∈ P) (hnot : v ∉ U) :
    16 * dist z p ≤ dist u v := by
  exact (h.outer u hu v hv hnot).trans
    ((mul_le_mul_of_nonneg_right hη dist_nonneg).trans_eq (one_mul _))

/-- Two clusters meeting at a prescribed point are comparable by inclusion. -/
theorem laminar (hη : η ≤ 1) (h : Annulus P η U p z) (g : Annulus P η V q w)
    {x : X} (hx : x ∈ U) (hy : x ∈ V) : U ⊆ V ∨ V ⊆ U := by
  by_cases huv : U ⊆ V
  · exact Or.inl huv
  right
  obtain ⟨a, ha, hna⟩ := Set.not_subset.mp huv
  intro b hb
  by_contra hnb
  have hxa : x ≠ a := by
    intro he
    exact hna (he ▸ hy)
  have hz := outer_le h hη hx (g.subset hb) hnb
  have hw := outer_le g hη hy (h.subset ha) hna
  linarith only [hz, hw, h.inner x hx a ha, g.inner x hy b hb, dist_pos.mpr hxa]

/-- An annulus for a strict subcluster is separated from the outer annulus
by at least the distance of the representatives. -/
theorem nested (hη : η ≤ 1) (h : Annulus P η U p z) (g : Annulus P η V q w)
    (hsub : V ⊆ U) (hne : U ≠ V) : dist p q ≤ dist z w := by
  have hn : ¬ U ⊆ V := fun hs => hne (Set.Subset.antisymm hs hsub)
  obtain ⟨a, ha, hna⟩ := Set.not_subset.mp hn
  have hq := hsub g.center
  have hw := outer_le g hη g.center (h.subset ha) hna
  have ht := dist_triangle z w p
  have hu := dist_triangle w q p
  rw [dist_comm q p] at hu
  linarith only [hw, ht, hu, h.inner q hq a ha, h.inner p h.center q hq,
                 dist_nonneg (x := p) (y := q)]

/-- The factor 1 - η/8 in the Lipschitz estimate, before division. -/
theorem annuli_separation (h0 : 0 ≤ η) (hη : η ≤ 1)
    (h : Annulus P η U p z) (g : Annulus P η V q w)
    (same : U = V → p = q) :
    (1 - η / 8) * dist p q ≤ dist z w := by
  have hc : (1 - η / 8) * dist p q ≤ dist p q :=
    (mul_le_mul_of_nonneg_right (show 1 - η / 8 ≤ 1 by linarith) dist_nonneg).trans_eq
      (one_mul _)
  by_cases he : U = V
  · rw [same he, dist_self, mul_zero]
    exact dist_nonneg
  by_cases hi : ∃ x, x ∈ U ∧ x ∈ V
  · obtain ⟨x, hx, hy⟩ := hi
    rcases laminar hη h g hx hy with hsub | hsub
    · have hh := nested hη g h hsub (Ne.symm he)
      rw [dist_comm q p, dist_comm w z] at hh
      exact hc.trans hh
    · exact hc.trans (nested hη h g hsub he)
  have hq : q ∉ U := fun hq => hi ⟨q, hq, g.center⟩
  have hp : p ∉ V := fun hp => hi ⟨p, h.center, hp⟩
  have hz := h.outer p h.center q (g.subset g.center) hq
  have hw := g.outer q g.center p (h.subset h.center) hp
  rw [dist_comm q p] at hw
  have ht := dist_triangle p z q
  rw [dist_comm p z] at ht
  linarith only [hz, hw, ht, dist_triangle z w q]

/-- One representative is fixed for each nonempty subset, independent of z. -/
noncomputable def rep (base : X) (U : Set X) : X := by
  classical
  exact if h : U.Nonempty then h.some else base

omit [MetricSpace X] in
lemma rep_mem (base : X) (hu : U.Nonempty) : rep base U ∈ U := by
  rw [rep, dite_eq_left hu]
  exact hu.some_mem

def Assigned (P : Set X) (η : ℝ) (base z p : X) : Prop :=
  ∃ U : Set X, p = rep base U ∧ Annulus P η U p z

variable {base : X}

/-- The partial prescription on all annuli is Lipschitz with the same constant. -/
theorem assigned_lipschitz (h0 : 0 ≤ η) (hη : η ≤ 1)
    (h : Assigned P η base z p) (g : Assigned P η base w q) :
    dist p q ≤ dist z w / (1 - η / 8) := by
  obtain ⟨U, hU, hu⟩ := h
  obtain ⟨V, hV, hv⟩ := g
  apply (le_div_iff₀ (show 0 < 1 - η / 8 by linarith)).mpr
  rw [mul_comm]
  exact annuli_separation h0 hη hu hv (fun he => hU.trans ((congrArg (rep base) he).trans hV.symm))

theorem assigned_unique (h0 : 0 ≤ η) (hη : η ≤ 1)
    (h : Assigned P η base z p) (g : Assigned P η base z q) : p = q := by
  have hu := assigned_lipschitz h0 hη h g
  rw [dist_self, zero_div] at hu
  exact dist_eq_zero.mp (le_antisymm hu dist_nonneg)

/-- Prescribed points belong to their singleton annuli. -/
theorem assigned_fixed (base : X) (h0 : 0 ≤ η) (hp : p ∈ P) : Assigned P η base p p := by
  refine ⟨{p}, ?_, ?_⟩
  · have hh := rep_mem base (show ({p} : Set X).Nonempty from ⟨p, rfl⟩)
    exact (Set.mem_singleton_iff.mp hh).symm
  refine ⟨Set.singleton_subset_iff.mpr hp, rfl, ?_, ?_⟩
  · intro u hu v hv
    rw [Set.mem_singleton_iff] at hu hv
    simp [hu, hv]
  · intro u _ v _ _
    rw [dist_self, mul_zero]
    exact mul_nonneg h0 dist_nonneg


/-- Outside every annulus, a chosen grid center has another prescribed
point at comparable distance. The hypotheses use the two bounds on D(z)
directly. The outer bound is stated without division. -/
theorem scale_witness (hη : η ≤ 1) (h0 : 0 < η)
    {h : ℝ} (hh : 0 < h) (hp : p ∈ P) (hnear : dist z p ≤ h)
    (hfar : ∀ u ∈ P, h / 2 < dist z u) (hoff : ¬ ∃ q, Assigned P η base z q) :
    ∃ q ∈ P, h / 16 ≤ dist p q ∧ η * dist p q ≤ 64 * h := by
  by_contra hgap
  let U := {u | u ∈ P ∧ dist p u < h / 16}
  have hpU : p ∈ U := ⟨hp, by rw [dist_self]; linarith only [hh]⟩
  have hsub : U ⊆ P := fun _ hu => hu.1
  let c := rep base U
  have hc : c ∈ U := rep_mem base ⟨p, hpU⟩
  apply hoff
  refine ⟨c, U, rfl, hsub, hc, ?_, ?_⟩
  · intro u hu v hv
    linarith only [dist_triangle_left u v p, hu.2, hv.2, hfar c (hsub hc)]
  · intro u hu v hv hnv
    have hlow : h / 16 ≤ dist p v := le_of_not_gt (fun hx => hnv ⟨hv, hx⟩)
    have hbig : 64 * h < η * dist p v :=
      lt_of_not_ge (fun hx => hgap ⟨v, hv, hlow, hx⟩)
    have htri := mul_le_mul_of_nonneg_left (dist_triangle p u v) h0.le
    have hu' := mul_le_mul_of_nonneg_right hη (dist_nonneg (x := p) (y := u))
    linarith only [hbig, htri, hu', hu.2, hnear, dist_triangle z p c, hc.2, hh]

/-- A single ordered pair cannot witness two usable dyadic grids whose
scale ratio exceeds 1024/η. -/
theorem scale_span {h : ℝ} {n : ℕ} (h0 : 0 < η) (hh : 0 < h)
    (hlo : (2:ℝ)^n * h / 16 ≤ dist p q) (hhi : η * dist p q ≤ 64 * h) :
    (2:ℝ)^n ≤ 1024 / η := by
  apply (le_div_iff₀ h0).mpr
  apply (mul_le_mul_iff_left₀ hh).mp
  linarith only [mul_le_mul_of_nonneg_left hlo h0.le, hhi]

end Annuli


section Rounding

/-- Nearest rounding in one coordinate, translated by the chosen center. -/
noncomputable def grid (p b h z : ℝ) :=
  p + (round ((z - p) / (b*h)) : ℝ) * (b*h)

theorem grid_half_step {p b h z : ℝ} (hb : 0 < b) (hh : 0 < h) :
    |grid p b h z - z| ≤ b * h / 2 := by
  have hp := mul_pos hb hh
  have hr := mul_le_mul_of_nonneg_right (abs_sub_round ((z-p) / (b*h))) hp.le
  rw [← abs_of_pos hp, ← abs_mul] at hr
  rw [abs_of_pos hp, sub_mul, div_mul_cancel₀ _ hp.ne'] at hr
  rw [abs_sub_comm, grid, ← sub_sub]
  linarith only [hr]

/-- Estimate (round) holds simultaneously in every coordinate. -/
theorem grid_round {ι : Type*} {b h D : ℝ} (hb : 0 < b) (hh : 0 < h)
    (hD : h / 2 < D) (p z : ι → ℝ) (i : ι) :
    |grid (p i) b h (z i) - z i| ≤ b * D := by
  apply (grid_half_step hb hh).trans
  linarith only [mul_lt_mul_of_pos_left hD hb]

end Rounding


section Extension

variable {X : Type*} [MetricSpace X] {η : ℝ} {P : Set X} {base : X}

/-- A scalar McShane extension of the partial prescription, clipped above
to the allowed interval. The lower bound holds before clipping. -/
theorem extend_coordinate (h0 : 0 ≤ η) (hη : η ≤ 1) (hb : base ∈ P)
    (f : X → ℝ) {l r : ℝ}
    (bounds : ∀ p ∈ P, l ≤ f p ∧ f p ≤ r)
    (coord : ∀ p q : X, |f p - f q| ≤ dist p q) :
    ∃ F : X → ℝ, (∀ z, l ≤ F z ∧ F z ≤ r) ∧
      (∀ z p, Assigned P η base z p → F z = f p) ∧
      (∀ x y, |F x - F y| ≤ dist x y / (1 - η / 8)) := by
  let d := 1 - η / 8
  have hd : 0 < d := by unfold d; linarith
  let S (x : X) := {t : ℝ | ∃ z p, Assigned P η base z p ∧ t = f p + dist x z / d}
  have ne (x : X) : (S x).Nonempty :=
    ⟨_, base, base, assigned_fixed base h0 hb, rfl⟩
  have low (x : X) : l ∈ lowerBounds (S x) := by
    rintro _ ⟨z, p, ⟨U, _, h⟩, rfl⟩
    exact le_add_of_le_of_nonneg (bounds p (h.subset h.center)).1
      (div_nonneg dist_nonneg hd.le)
  have step (x y : X) : sInf (S x) ≤ sInf (S y) + dist x y / d := by
    apply sub_le_iff_le_add.mp
    apply le_csInf (ne y)
    rintro _ ⟨z, p, h, rfl⟩
    have up : sInf (S x) ≤ f p + dist x z / d :=
      csInf_le ⟨l, low x⟩ ⟨z, p, h, rfl⟩
    have htri := div_le_div_of_nonneg_right (dist_triangle x y z) hd.le
    rw [add_div] at htri
    linarith only [up, htri]
  let F (x : X) := min (sInf (S x)) r
  have one (x y : X) : F x - F y ≤ dist x y / d := by
    unfold F
    rcases le_total (sInf (S y)) r with hl | hr
    · rw [min_eq_left hl]
      exact sub_le_iff_le_add'.mpr ((min_le_left _ _).trans (step x y))
    · rw [min_eq_right hr]
      exact (sub_nonpos.mpr (min_le_right _ _)).trans (div_nonneg dist_nonneg hd.le)
  refine ⟨F, ?_, ?_, ?_⟩
  · intro x
    have hlr := le_trans (bounds base hb).1 (bounds base hb).2
    exact ⟨le_min (le_csInf (ne x) (fun _ h => low x h)) hlr, min_le_right _ _⟩
  · intro z p h
    have hp : p ∈ P := by
      obtain ⟨U, _, hu⟩ := h
      exact hu.subset hu.center
    unfold F
    apply le_antisymm
    · apply (min_le_left _ _).trans
      apply csInf_le ⟨l, low z⟩
      exact ⟨z, p, h, by rw [dist_self, zero_div, add_zero]⟩
    · apply le_min _ (bounds p hp).2
      apply le_csInf (ne z)
      rintro _ ⟨w, q, g, rfl⟩
      have ht : f p - f q ≤ dist z w / d :=
        (le_abs_self _).trans ((coord p q).trans (assigned_lipschitz h0 hη h g))
      linarith only [ht]
  · intro x y
    apply abs_sub_le_iff.mpr
    exact ⟨one x y, by rw [dist_comm x y]; exact one y x⟩

/-- Assemble all coordinates in an arbitrary axis-parallel box. -/
theorem extend_box {ι : Type*} (h0 : 0 ≤ η) (hη : η ≤ 1) (hb : base ∈ P)
    (v : X → ι → ℝ) (l r : ι → ℝ)
    (bounds : ∀ p ∈ P, ∀ i, l i ≤ v p i ∧ v p i ≤ r i)
    (coord : ∀ p q : X, ∀ i, |v p i - v q i| ≤ dist p q) :
    ∃ F : X → ι → ℝ, (∀ z i, l i ≤ F z i ∧ F z i ≤ r i) ∧
      (∀ z p, Assigned P η base z p → F z = v p) ∧
      (∀ x y i, |F x i - F y i| ≤ dist x y / (1 - η / 8)) := by
  have data (i : ι) := extend_coordinate h0 hη hb (fun x => v x i)
    (l := l i) (r := r i) (fun p hp => bounds p hp i) (fun p q => coord p q i)
  refine ⟨fun z i => (data i).choose z, ?_, ?_, ?_⟩
  · exact fun z i => (data i).choose_spec.1 z
  · exact fun z p h => funext (fun i => (data i).choose_spec.2.1 z p h)
  · exact fun x y i => (data i).choose_spec.2.2 x y

end Extension


section Codes

/-- Choose the grid exponent just above a positive distance. -/
theorem dyadic_upper {d : ℝ} (hd : 0 < d) :
    ∃ j : ℤ, (2:ℝ)^j / 2 < d ∧ d ≤ (2:ℝ)^j := by
  obtain ⟨i, hi, hi'⟩ := exists_mem_Ioc_zpow hd (show (1:ℝ) < 2 by norm_num)
  refine ⟨i+1, ?_, hi'⟩
  rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_one]
  linarith only [hi]

/-- Encode the scale by its offset from the largest dyadic power below
16 times the distance of a witnessing pair. -/
noncomputable def top (d : ℝ) : ℤ := by
  exact if hd : 0 < d then
    (exists_mem_Ico_zpow (show 0 < 16*d by positivity) (show (1:ℝ) < 2 by norm_num)).choose
  else 0

theorem scale_code {η d : ℝ} {M : ℕ} {j : ℤ} (hη : 0 < η)
    (hM : 1024 / η < (2:ℝ)^M)
    (hlo : (2:ℝ)^j / 16 ≤ d) (hhi : η*d ≤ 64 * (2:ℝ)^j) :
    ∃ n : Fin M, top d - (n.val : ℤ) = j := by
  have hj := zpow_pos (by norm_num : (0:ℝ) < 2) j
  have hd : 0 < d := by linarith only [hlo, hj]
  have htwo : (1:ℝ) < 2 := by norm_num
  have ht : 16*d ∈ Set.Ico ((2:ℝ)^(top d)) ((2:ℝ)^(top d + 1)) := by
    unfold top
    rw [dite_eq_left hd]
    exact (exists_mem_Ico_zpow (show 0 < 16*d by positivity) htwo).choose_spec
  have hpos : j ≤ top d := by
    by_contra h
    have hshift : top d + 1 ≤ j := by omega
    linarith only [zpow_le_zpow_right₀ htwo.le hshift, ht.2, hlo]
  have hlt : top d < (M:ℤ) + j := by
    by_contra hh
    have hu := zpow_le_zpow_right₀ htwo.le (le_of_not_gt hh)
    rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_natCast] at hu
    have hn := mul_lt_mul_of_pos_right ((div_lt_iff₀ hη).mp hM) hj
    have ht' := mul_le_mul_of_nonneg_left (hu.trans ht.1) hη.le
    linarith only [hhi, hn, ht']
  exact ⟨⟨(top d - j).toNat, by omega⟩, by simp only [Int.toNat_of_nonneg (sub_nonneg.mpr hpos)]; ring⟩

/-- Every rounded coordinate has an index with magnitude at most N,
provided N is at least 1/b + 1/2. -/
theorem coordinate_code {z p b h : ℝ} {N : ℕ} (hb : 0 < b) (hh : 0 < h)
    (hN : 1 / b + 1 / 2 ≤ (N:ℝ)) (hz : |z-p| ≤ h) :
    ∃ i : Fin (2*N+1), grid p b h z = p + ((i.val:ℝ)-N)*(b*h) := by
  let t := (z-p)/(b*h)
  have ht : |t| ≤ 1 / b := by
    unfold t
    rw [abs_div, abs_of_pos (mul_pos hb hh)]
    apply (div_le_iff₀ (mul_pos hb hh)).mpr
    rw [← mul_assoc, div_mul_cancel₀ _ hb.ne', one_mul]
    exact hz
  have hs : |(round t:ℝ)| ≤ (N:ℝ) := by
    have hr := abs_sub_round t
    have ha := abs_sub_le (round t:ℝ) t 0
    rw [sub_zero, sub_zero, abs_sub_comm (round t:ℝ)] at ha
    linarith only [ha, hr, ht, hN]
  have hi : |round t| ≤ (N:ℤ) := by
    apply (Int.cast_le (R := ℝ)).mp
    rw [Int.cast_abs, Int.cast_natCast]
    exact hs
  obtain ⟨hl, hu⟩ := abs_le.mp hi
  let i : Fin (2*N+1) := ⟨(round t + (N:ℤ)).toNat, by omega⟩
  have he : (i.val : ℤ) = round t + N := Int.toNat_of_nonneg (by omega)
  have hr := congrArg (fun a : ℤ => (a:ℝ)) he
  simp only [Int.cast_natCast, Int.cast_add] at hr
  refine ⟨i, ?_⟩
  change p + (round t : ℝ) * (b*h) = _
  rw [hr, add_sub_cancel_right]

end Codes


section FiniteRange

/-- The cube is endowed with the maximum metric. -/
abbrev Cube (k : ℕ) := Fin k → ℝ

variable {k M N : ℕ} {η b : ℝ} {P : Finset (Cube k)} {base : Cube k}

abbrev Code (P : Finset (Cube k)) (M N : ℕ) :=
  (↥P) × (↥P) × Fin M × (Fin k → Fin (2*N+1))

noncomputable def decode (b : ℝ) (c : Code P M N) : Cube k :=
  let p := c.1.val
  let q := c.2.1.val
  let j := top (dist p q) - (c.2.2.1.val : ℤ)
  fun i => p i + (((c.2.2.2 i).val:ℝ)-N) * (b * (2:ℝ)^j)

/-- Off the annuli, nearest grid rounding can always be encoded.
The error bound holds against every prescribed point. -/
theorem encode_grid (h0 : 0 < η) (hη : η ≤ 1) (hb : 0 < b) (hp : P.Nonempty)
    (hM : 1024 / η < (2:ℝ)^M) (hN : 1 / b + 1 / 2 ≤ (N:ℝ))
    (z : Cube k) (hoff : ¬ ∃ q, Assigned (P : Set (Cube k)) η base z q) :
    ∃ c : Code P M N, ∀ u ∈ P, dist (decode b c) z ≤ b * dist z u := by
  classical
  obtain ⟨p, hpm, hmin⟩ := P.exists_min_image (dist z) hp
  have hzp : 0 < dist z p := by
    apply dist_pos.mpr
    intro he
    subst z
    exact hoff ⟨p, assigned_fixed base h0.le hpm⟩
  obtain ⟨j, hj, hnear⟩ := dyadic_upper hzp
  have hh := zpow_pos (by norm_num : (0:ℝ) < 2) j
  obtain ⟨q, hqm, hlo, hhi⟩ := scale_witness hη h0 hh (p := p) hpm hnear
    (fun u hu => hj.trans_le (hmin u hu)) hoff
  obtain ⟨n, hn⟩ := scale_code h0 hM hlo hhi
  have coord (i : Fin k) : |z i - p i| ≤ (2:ℝ)^j := by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist z p i).trans hnear
  have data (i : Fin k) := coordinate_code hb hh hN (coord i)
  let c : Code P M N := (⟨p, hpm⟩, ⟨q, hqm⟩, n, fun i => (data i).choose)
  refine ⟨c, ?_⟩
  intro u hu
  apply (dist_pi_le_iff (mul_nonneg hb.le dist_nonneg)).mpr
  intro i
  rw [Real.dist_eq]
  have eq : decode b c i = grid (p i) b ((2:ℝ)^j) (z i) := by
    simp only [decode, c, hn]
    exact (data i).choose_spec.symm
  rw [eq]
  exact grid_round hb hh (hj.trans_le (hmin u hu)) p z i

/-- The geometric stage of the finite-transport construction. The two
budget conditions permit M = 1 + floor(log₂(1024/η)) and
N = ceil(1/b + 1/2), or any larger budgets. No measurability or transport
duality is asserted by this theorem. -/
theorem finite_range (h0 : 0 < η) (hη : η ≤ 1) (hb : 0 < b)
    (hbase : base ∈ P) (l r : Cube k)
    (bounds : ∀ p ∈ P, ∀ i, l i ≤ p i ∧ p i ≤ r i)
    (hM : 1024 / η < (2:ℝ)^M) (hN : 1 / b + 1 / 2 ≤ (N:ℝ)) :
    ∃ (F Q : Cube k → Cube k) (S : Finset (Cube k)),
      P ⊆ S ∧ (∀ y ∈ S, ∀ i, l i ≤ y i ∧ y i ≤ r i) ∧
      S.card ≤ P.card + P.card * (P.card * (M * (2*N+1)^k)) ∧
      (∀ z, F (Q z) ∈ S) ∧
      (∀ p ∈ P, F (Q p) = p) ∧
      (∀ z, ∀ p ∈ P, dist (Q z) z ≤ b * dist z p) ∧
      (∀ z w, dist (F z) (F w) ≤ dist z w / (1 - η / 8)) := by
  classical
  obtain ⟨F, hF, hassign, hLip⟩ :=
    extend_box h0.le hη (P := (P : Set (Cube k))) (base := base) hbase (fun p => p)
      l r bounds (fun p q i => by rw [← Real.dist_eq]; exact dist_le_pi_dist p q i)
  let codebook := (Finset.univ : Finset (Code P M N)).image (fun c => F (decode b c))
  let S := P ∪ codebook
  have lift (z : Cube k) : ∃ t : Cube k, F t ∈ S ∧
      (∀ p ∈ P, dist t z ≤ b * dist z p) ∧ (z ∈ P → F t = z) := by
    by_cases h : ∃ q, Assigned (P : Set (Cube k)) η base z q
    · obtain ⟨q, hq⟩ := h
      have he : F z = q := hassign z q hq
      refine ⟨z, Finset.mem_union.mpr (Or.inl ?_), ?_, ?_⟩
      · rw [he]
        obtain ⟨U, _, hu⟩ := hq
        exact hu.subset hu.center
      · intro p _
        rw [dist_self]
        exact mul_nonneg hb.le dist_nonneg
      · exact fun hz => hassign z z (assigned_fixed base h0.le hz)
    · obtain ⟨c, hc⟩ := encode_grid h0 hη hb (show P.Nonempty from ⟨base, hbase⟩) hM hN z h
      refine ⟨decode b c, Finset.mem_union.mpr (Or.inr ?_), hc, ?_⟩
      · exact Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩
      · intro hz
        exact (h ⟨z, assigned_fixed base h0.le hz⟩).elim
  refine ⟨F, fun z => (lift z).choose, S, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun _ hp => Finset.mem_union.mpr (Or.inl hp)
  · intro y hy i
    rcases Finset.mem_union.mp hy with hy | hy
    · exact bounds y hy i
    · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hy
      exact hF _ i
  · apply (Finset.card_union_le P codebook).trans
    apply Nat.add_le_add_left
    apply Finset.card_image_le.trans
    simp only [Finset.card_univ, Code, Fintype.card_prod, Fintype.card_pi_const,
      Fintype.card_fin, Fintype.card_coe]
    exact le_rfl
  · exact fun z => (lift z).choose_spec.1
  · exact fun z hz => (lift z).choose_spec.2.2 hz
  · exact fun z => (lift z).choose_spec.2.1
  · intro z w
    apply (dist_pi_le_iff (div_nonneg dist_nonneg (show 0 ≤ 1 - η / 8 by linarith))).mpr
    intro i
    rw [Real.dist_eq]
    exact hLip z w i

end FiniteRange


section Smoothing

variable {k : ℕ} {a b η D E Δ : ℝ}

/-- Distance to the prescribed points changes by at most the base distance,
using nearest points in both directions. -/
theorem distance_change {X : Type*} [MetricSpace X]
    {x y : X} {P : Set X} {p q : X} (hp : p ∈ P) (hq : q ∈ P)
    (hx : ∀ u ∈ P, dist x p ≤ dist x u) (hy : ∀ u ∈ P, dist y q ≤ dist y u) :
    |dist x p - dist y q| ≤ dist x y := by
  apply abs_sub_le_iff.mpr
  constructor
  · linarith only [hx q hq, dist_triangle x y q]
  · linarith only [hy p hp, dist_triangle_left y p x, dist_comm x y]

/-- Use the same vector in both cubes. This is a pointwise bound for
the coupling, before taking any expectation. -/
theorem same_vector (ha : 0 ≤ a) (x y u : Cube k) (hu : ∀ i, |u i| ≤ 1)
    (hDE : |D-E| ≤ dist x y) :
    dist (fun i => x i + a*D*u i) (fun i => y i + a*E*u i) ≤ (1+a)*dist x y := by
  apply (dist_pi_le_iff (mul_nonneg (by linarith) dist_nonneg)).mpr
  intro i
  rw [Real.dist_eq]
  have hi : |x i-y i| ≤ dist x y := by
    rw [← Real.dist_eq]
    exact dist_le_pi_dist x y i
  have hu' : |(D-E)*u i| ≤ dist x y := by
    rw [abs_mul]
    exact (mul_le_mul hDE (hu i) (abs_nonneg _) dist_nonneg).trans_eq (mul_one _)
  have he : (x i+a*D*u i)-(y i+a*E*u i) = (x i-y i)+a*((D-E)*u i) := by ring
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonneg ha, add_mul, one_mul]
  exact add_le_add hi (mul_le_mul_of_nonneg_left hu' ha)

/-- The common length of two closed intervals with given centers and radii. -/
noncomputable def overlap (x y r s : ℝ) := max 0 (min (x+r) (y+s) - max (x-r) (y-s))

/-- Each coordinate of the larger cube loses at most 2(1+a)Δ in length.
No positivity of the smaller radius is needed. -/
theorem interval_loss {x y : ℝ} (ha : 0 ≤ a) (hxy : |x-y| ≤ Δ) (hDE : |D-E| ≤ Δ) :
    2*a*D - overlap x y (a*D) (a*E) ≤ 2*(1+a)*Δ := by
  have hδ := le_trans (abs_nonneg _) hxy
  have hl := mul_le_mul_of_nonneg_left (abs_sub_le_iff.mp hDE).1 ha
  have hδ' := mul_nonneg ha hδ
  have hleft : max (x-a*D) (y-a*E) ≤ x-a*D + (1+a)*Δ := by
    apply max_le
    · linarith only [hδ, hδ']
    · linarith only [hl, (abs_sub_le_iff.mp hxy).2]
  have hright : x+a*D - (1+a)*Δ ≤ min (x+a*D) (y+a*E) := by
    apply le_min
    · linarith only [hδ, hδ']
    · linarith only [hl, (abs_sub_le_iff.mp hxy).1]
  have hraw := le_max_right 0 (min (x+a*D) (y+a*E) - max (x-a*D) (y-a*E))
  unfold overlap
  linarith only [hleft, hright, hraw]

/-- The missing mass for a product of retained fractions is bounded
by the sum of the missing fractions. -/
theorem product_loss (v : ℕ → ℝ) {δ : ℝ} (n : ℕ)
    (h : ∀ i < n, 0 ≤ v i ∧ v i ≤ 1 ∧ 1-v i ≤ δ) :
    0 ≤ ∏ i ∈ Finset.range n, v i ∧ (∏ i ∈ Finset.range n, v i) ≤ 1 ∧
    1 - (∏ i ∈ Finset.range n, v i) ≤ (n:ℝ)*δ := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨hl, hu, hd⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨ha, hb, hc⟩ := h n (by omega)
    rw [Finset.prod_range_succ, Nat.cast_succ]
    refine ⟨mul_nonneg hl ha, ?_, ?_⟩
    · exact (mul_le_mul hu hb ha zero_le_one).trans_eq (one_mul _)
    · linarith only [hd, hc, mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hb)]

/-- For positive larger radius, the deficit of the product of overlap
fractions has the required TV bound, including a zero smaller radius.
This statement is about lengths, independent of the measure formalism. -/
theorem cube_overlap {x y : ℕ → ℝ} (ha : 0 < a) (hD : 0 < D)
    (hxy : ∀ i < k, |x i - y i| ≤ Δ) (hDE : |D-E| ≤ Δ) :
    1 - (∏ i ∈ Finset.range k, overlap (x i) (y i) (a*D) (a*E) / (2*a*D)) ≤
      k * ((1+a)*Δ/(a*D)) := by
  apply (product_loss _ k ?_).2.2
  intro i hi
  have hpos : 0 < 2*a*D := by positivity
  refine ⟨div_nonneg (le_max_left _ _) hpos.le, ?_, ?_⟩
  · rw [div_le_iff₀ hpos, one_mul]
    unfold overlap
    apply max_le hpos.le
    linarith only [min_le_left (x i+a*D) (y i+a*E), le_max_left (x i-a*D) (y i-a*E)]
  · have hlen := interval_loss ha.le (hxy i hi) hDE
    have he : (1+a)*Δ/(a*D) = (2*((1+a)*Δ))/(2*a*D) := by
      rw [mul_assoc 2 a, mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
    rw [he, sub_le_iff_le_add, ← add_div, le_div_iff₀ hpos, one_mul]
    linarith only [hlen]

end Smoothing


section Error

variable {a b η D E Δ K tv : ℝ} {k : ℕ}

/-- The rounding error is small on either sampling cube. The point p is
chosen nearest to the center x, and E is the larger of the two distances. -/
theorem local_error {X : Type*} [MetricSpace X] {x z p : X} {Q : X → X}
    {f : X → ℝ} (hf : ∀ x y, |f x - f y| ≤ K * dist x y)
    (hK : 0 ≤ K) (hb : 0 ≤ b) (ha : 0 ≤ a)
    (hround : dist (Q z) z ≤ b * dist z p)
    (hD : dist x p ≤ E) (hz : dist z x ≤ a * dist x p) :
    |f (Q z) - f z| ≤ K * b * (1+a) * E := by
  have hd : dist z p ≤ (1+a)*E := by
    linarith only [dist_triangle z x p, hz, hD, mul_le_mul_of_nonneg_left hD ha]
  calc
    _ ≤ K * dist (Q z) z := hf _ _
    _ ≤ K * (b * ((1+a)*E)) :=
      mul_le_mul_of_nonneg_left (hround.trans (mul_le_mul_of_nonneg_left hd hb)) hK
    _ = _ := by ring

/-- Combining the common-vector estimate and the total variation estimate.
K is the Lipschitz constant for the extension and b is the grid fraction.
The algebraic hypotheses avoid repeated inverses. -/
theorem smoothing_cost (ha : 0 < a) (ha' : a ≤ 1/8) (hD : 0 < D)
    (hΔ : 0 ≤ Δ) (hb : 0 ≤ b) (hbk : 2*b*k = a*a) (hK : (1-a)*K = 1)
    (htv : tv ≤ k * ((1+a)*Δ/(a*D))) :
    K*(1+a)*Δ + 2*K*b*(1+a)*D*tv ≤ (1+8*a)*Δ := by
  have hm : 0 < 1-a := by linarith only [ha']
  rw [← mul_div_assoc] at htv
  have htv' := (le_div_iff₀ (mul_pos ha hD)).mp htv
  have hsmall : 2*b*D*tv ≤ 2*a*Δ := by
    apply (mul_le_mul_iff_right₀ ha).mp
    calc
      a*(2*b*D*tv) = 2*b*(tv*(a*D)) := by ring
      _ ≤ 2*b*(k*((1+a)*Δ)) := mul_le_mul_of_nonneg_left htv' (by positivity)
      _ = a*a*((1+a)*Δ) := by rw [← mul_assoc, hbk]
      _ ≤ a*(2*a*Δ) := by
        have h := mul_le_mul_of_nonneg_right (show 1+a ≤ 2 by linarith) (show 0 ≤ a*a*Δ by positivity)
        linarith only [h]
  apply (mul_le_mul_iff_right₀ hm).mp
  calc
    _ = ((1-a)*K) * ((1+a)*(Δ+2*b*D*tv)) := by ring
    _ = (1+a)*(Δ+2*b*D*tv) := by rw [hK, one_mul]
    _ ≤ (1+a)*(Δ+2*a*Δ) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hsmall _) (by positivity)
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right (show 10*a ≤ 4 by linarith)
        (show 0 ≤ a*Δ by positivity)
      linarith only [h]

/-- The constants from the manuscript and a bound on the absolute
difference of two means, decomposed into a smooth term and a remainder. -/
theorem transport_error (h0 : 0 < η) (hη : η ≤ 1) (hk : 0 < k)
    (hD : 0 < D) (hΔ : 0 ≤ Δ) (ha : a = η/8) (hb : b = η^2/(128*k))
    (hK : K = 1/(1-a)) (htv : tv ≤ k * ((1+a)*Δ/(a*D)))
    {s e : ℝ} (hs : |s| ≤ K*(1+a)*Δ) (he : |e| ≤ 2*K*b*(1+a)*D*tv) :
    |s+e| ≤ (1+η)*Δ := by
  have ha0 : 0 < a := by rw [ha]; positivity
  have ha' : a ≤ 1/8 := by linarith only [ha,hη]
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  have hbk : 2*b*k = a*a := by
    rw [ha, hb]
    have hk' : (k : ℝ) ≠ 0 := by positivity
    have eq : η ^ 2 / (128*(k:ℝ)) = η ^ 2 / 128 / (k:ℝ) :=
      by rw [div_mul_eq_div_div]
    rw [eq, mul_assoc 2, div_mul_cancel₀ _ hk']
    ring
  have hK' : (1-a)*K = 1 := by
    rw [hK, mul_comm, div_mul_cancel₀ _ (by linarith only [ha'])]
  apply (abs_add_le s e).trans
  apply (add_le_add hs he).trans
  have hs' := smoothing_cost ha0 ha' hD hΔ hb0 hbk hK' htv
  rwa [show 8*a = η by linarith only [ha]] at hs'

end Error

#print axioms laminar
#print axioms annuli_separation
#print axioms assigned_lipschitz
#print axioms assigned_unique
#print axioms assigned_fixed
#print axioms scale_witness
#print axioms scale_span
#print axioms grid_round
#print axioms extend_box
#print axioms scale_code
#print axioms coordinate_code
#print axioms encode_grid
#print axioms finite_range
#print axioms distance_change
#print axioms same_vector
#print axioms cube_overlap
#print axioms local_error
#print axioms transport_error

end FlowCube
