import FlowTransport
import Mathlib.Data.Nat.Size

/-!
# Rational data for finite transport

The executable function `candidates` enumerates dyadic exponents without
scanning the gaps between different terminal distances. The correctness
theorem covers every exponent allowed by the geometric scale comparison.

The remaining results concern exact rationality. They show that the
clipped extension used to generate the states takes rational values on
the decoded grid, including when an outer radius is unbounded. For a
finite rational list of labels, `rational_support` therefore supplies a
real feasible point for linear constraints with rational coefficients.
No implementation or bit-complexity bound for a linear solver is assumed.
-/

namespace FlowRational
open FlowCube FlowLift

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- A positive n with b binary digits lies in [2^(b-1), 2^b). -/
private theorem digits {n : ℕ} (hn : 0 < n) :
    (2:ℝ)^n.size ≤ 2*n ∧ (n:ℝ) < 2^n.size := by
  have hs := Nat.size_pos.mpr hn
  have h := Nat.lt_size.mp (show n.size-1 < n.size by omega)
  have h' := Nat.mul_le_mul_left 2 h
  rw [← pow_succ', Nat.sub_add_cancel hs] at h'
  exact ⟨by exact_mod_cast h', by exact_mod_cast Nat.lt_size_self n⟩

def bitDiff (q : ℚ) : ℤ := (q.num.natAbs.size : ℤ) - q.den.size

/-- One comparison between integers determines the rounding direction. -/
def logFloor (q : ℚ) : ℤ :=
  if 2^q.num.natAbs.size * q.den ≤ q.num.natAbs * 2^q.den.size then
    bitDiff q else bitDiff q - 1

theorem logFloor_spec {q : ℚ} (hq : 0 < q) :
    (2:ℝ)^(logFloor q) ≤ q ∧ (q:ℝ) < 2^(logFloor q + 1) := by
  let n := q.num.natAbs
  let d := q.den
  have hn : 0 < n := by unfold n; have := Rat.num_pos.mpr hq; omega
  have hd : 0 < d := q.den_pos
  obtain ⟨hnl,hnu⟩ := digits hn
  obtain ⟨hdl,hdu⟩ := digits hd
  have he : (q:ℝ) = (n:ℝ)/d := by
    rw [Rat.cast_def, ← Int.natAbs_of_nonneg (Rat.num_pos.mpr hq).le, Int.cast_natCast]
  have hb : (2:ℝ)^(bitDiff q) = 2^n.size / 2^d.size := by
    unfold bitDiff
    rw [zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0), zpow_natCast, zpow_natCast]
  have hp : (0:ℝ) < d := by positivity
  have hh : (0:ℝ) < (2:ℝ)^d.size := by positivity
  unfold logFloor
  split
  next h =>
    rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_one, he, hb,
      div_le_div_iff₀ hh hp, div_mul_eq_mul_div, div_lt_div_iff₀ hp hh]
    constructor
    · change 2^n.size * d ≤ n * 2^d.size at h
      exact_mod_cast h
    · have h1 := mul_lt_mul_of_pos_right hnu hh
      have h2 := mul_le_mul_of_nonneg_left hdl (show (0:ℝ) ≤ 2^n.size by positivity)
      linarith only [h1,h2]
  next h =>
    rw [sub_add_cancel, zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0), zpow_one, he, hb,
      div_div, div_le_div_iff₀ (by positivity) hp, div_lt_div_iff₀ hp hh]
    constructor
    · have h1 := mul_le_mul_of_nonneg_right hnl hp.le
      have h2 := mul_lt_mul_of_pos_left hdu (show (0:ℝ) < n by positivity)
      linarith only [h1,h2]
    · change ¬ 2^n.size * d ≤ n * 2^d.size at h
      exact_mod_cast lt_of_not_ge h


/-- This executable version of the top exponent agrees with the geometric
proof's choice. Zero distances have no role and get the default value 0. -/
def topIndex (d : ℚ) : ℤ := if 0 < d then logFloor d + 4 else 0

theorem topIndex_spec (d : ℚ) : topIndex d = FlowCube.top (d:ℝ) := by
  by_cases hd : 0 < d
  · have hp : (0:ℝ) < d := Rat.cast_pos.mpr hd
    have h : 16*(d:ℝ) ∈ Set.Ico ((2:ℝ)^(FlowCube.top (d:ℝ)))
        ((2:ℝ)^(FlowCube.top (d:ℝ)+1)) := by
      unfold FlowCube.top
      rw [dite_eq_left hp]
      exact (exists_mem_Ico_zpow (show 0 < 16*(d:ℝ) by positivity)
        (by norm_num : (1:ℝ)<2)).choose_spec
    have h' : 16*(d:ℝ) ∈ Set.Ico ((2:ℝ)^(topIndex d)) ((2:ℝ)^(topIndex d + 1)) := by
      obtain ⟨h1,h2⟩ := logFloor_spec hd
      unfold topIndex
      rw [ite_eq_left hd, Set.mem_Ico, show logFloor d + 4 + 1 = logFloor d + 1 + 4 by omega,
        zpow_add₀ (by norm_num : (2:ℝ) ≠ 0) _ 4, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0) _ 4]
      norm_num
      constructor <;> linarith only [h1,h2]
    have ha := (zpow_lt_zpow_iff_right₀ (show (1:ℝ) < 2 by norm_num)).mp (h.1.trans_lt h'.2)
    have hb := (zpow_lt_zpow_iff_right₀ (show (1:ℝ) < 2 by norm_num)).mp (h'.1.trans_lt h.2)
    omega
  · have hp : ¬ (0:ℝ) < d := mt Rat.cast_pos.mp hd
    simp only [topIndex, FlowCube.top, ite_eq_right hd, dite_eq_right hp]

/-- The cutoff adapts to the requested accuracy, independently of the
sizes of the numerator and denominator used to store it. -/
def width (η : ℚ) : ℕ := (11 - logFloor η).toNat

theorem width_ok {η : ℚ} (hη : 0 < η) (hu : η ≤ 1) :
    1024 / (η:ℝ) < 2^(width η) ∧ width η ≤ scaleSlots (η:ℝ) := by
  obtain ⟨h1,h2⟩ := logFloor_spec hη
  have hp : (0:ℝ) < η := Rat.cast_pos.mpr hη
  have hu' : (η:ℝ) ≤ 1 := by exact_mod_cast hu
  have hn : logFloor η ≤ 0 := (zpow_le_zpow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp
    (by rw [zpow_zero]; exact h1.trans hu')
  have he : (width η:ℤ) = 11 - logFloor η := Int.toNat_of_nonneg (by omega)
  have hw : (2:ℝ)^(width η) = 2048 / 2^(logFloor η) := by
    rw [← zpow_natCast, he, zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0)]
    norm_num
  constructor
  · rw [hw, div_lt_div_iff₀ hp (by positivity)]
    linarith only [h1,hp]
  · by_contra h
    have hl := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num)
      (show scaleSlots (η:ℝ)+1 ≤ width η by omega)
    rw [hw, pow_succ, le_div_iff₀ (by positivity)] at hl
    rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_one] at h2
    have hs : 1024 / (η:ℝ) < (scaleSlots (η:ℝ) : ℝ) := by
      simpa only [scaleSlots,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one (1024/(η:ℝ))
    have hsn : 0 < scaleSlots (η:ℝ) := Nat.succ_pos _
    have hs' : 2 * (scaleSlots (η:ℝ):ℝ) ≤ 2^(scaleSlots (η:ℝ)) := by
      have aux := Nat.lt_two_pow_self (n := scaleSlots (η:ℝ) - 1)
      have aux' : scaleSlots (η:ℝ) ≤ 2^(scaleSlots (η:ℝ)-1) := by omega
      have aux'' := Nat.mul_le_mul_left 2 aux'
      rw [← pow_succ',Nat.sub_add_cancel hsn] at aux''
      exact_mod_cast aux''
    have h3 := mul_le_mul_of_nonneg_right hs' hp.le
    have h5 := (div_lt_iff₀ hp).mp hs
    have h4 := mul_lt_mul_of_pos_left h2
      (show (0:ℝ) < 2^(scaleSlots (η:ℝ)) by positivity)
    linarith only [hl,h3,h4,h5]


def candidates (d η : ℚ) : List ℤ :=
  (List.range (width η)).map fun n : ℕ => topIndex d - (n:ℤ)

theorem candidates_length {η : ℚ} (d : ℚ) (hη : 0 < η) (hu : η ≤ 1) :
    (candidates d η).length ≤ scaleSlots (η:ℝ) := by
  simpa only [candidates, List.length_map, List.length_range] using (width_ok hη hu).2

theorem candidates_cover {η d : ℚ} {j : ℤ} (hη : 0 < η) (hu : η ≤ 1)
    (hlo : (2:ℝ)^j / 16 ≤ d) (hhi : (η:ℝ)*d ≤ 64 * (2:ℝ)^j) :
    j ∈ candidates d η := by
  obtain ⟨n, hn⟩ := scale_code (Rat.cast_pos.mpr hη) (width_ok hη hu).1 hlo hhi
  exact List.mem_map.mpr ⟨n.val, List.mem_range.mpr n.isLt, by rw [topIndex_spec]; exact hn⟩

theorem candidates_bits {d η : ℚ} {j : ℤ} (hj : j ∈ candidates d η) :
    j.natAbs ≤ 12 + d.num.natAbs.size + d.den.size + η.den.size := by
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hj
  have hn' := List.mem_range.mp hn
  unfold width logFloor bitDiff at hn'
  unfold topIndex logFloor bitDiff
  split_ifs at * <;> omega


section RationalBox

open Finset

variable {k : ℕ} {η x y : ℝ}

/-- Being the image of a rational under the canonical embedding. -/
def IsQ (x : ℝ) : Prop := ∃ q : ℚ, x = (q:ℝ)

def RationalPoint (p : Cube k) : Prop := ∀ i, IsQ (p i)

theorem IsQ.add (hx : IsQ x) (hy : IsQ y) : IsQ (x+y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a+b,(Rat.cast_add a b).symm⟩

theorem IsQ.sub (hx : IsQ x) (hy : IsQ y) : IsQ (x-y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a-b,(Rat.cast_sub a b).symm⟩

theorem IsQ.mul (hx : IsQ x) (hy : IsQ y) : IsQ (x*y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a*b,(Rat.cast_mul a b).symm⟩

theorem IsQ.div (hx : IsQ x) (hy : IsQ y) : IsQ (x/y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a/b,(Rat.cast_div a b).symm⟩

theorem IsQ.abs (hx : IsQ x) : IsQ |x| := by
  obtain ⟨a,rfl⟩ := hx
  exact ⟨|a|,(Rat.cast_abs a).symm⟩

theorem IsQ.min (hx : IsQ x) (hy : IsQ y) : IsQ (min x y) := by
  rcases le_total x y with h|h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

theorem rational_dist (hk : 0 < k) {x y : Cube k}
    (hx : RationalPoint x) (hy : RationalPoint y) : IsQ (dist x y) := by
  have h : (univ : Finset (Fin k)).Nonempty := ⟨⟨0,hk⟩,mem_univ _⟩
  obtain ⟨i,_,hi⟩ := univ.exists_max_image (fun j => dist (x j) (y j)) h
  have he : dist x y = dist (x i) (y i) :=
    le_antisymm ((dist_pi_le_iff dist_nonneg).mpr fun j => hi j (mem_univ _))
      (dist_le_pi_dist x y i)
  rw [he, Real.dist_eq]
  exact ((hx i).sub (hy i)).abs

/-- Move radially to the nearest allowed radius. -/
private theorem radial (hk : 0 < k) (p x : Cube k) {r : ℝ} (hr : 0 ≤ r) :
    ∃ z, dist z p = r ∧ dist x z = |dist x p - r| := by
  by_cases h : x = p
  · subst x
    let _ : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
    refine ⟨(fun _ => r) + p, ?_, ?_⟩
    · rw [dist_eq_norm_sub, add_sub_cancel_right, pi_norm_const,
        Real.norm_eq_abs, abs_of_nonneg hr]
    · rw [dist_comm p, dist_eq_norm_sub, add_sub_cancel_right, pi_norm_const,
        Real.norm_eq_abs, dist_self, zero_sub, abs_neg]
  have hp := dist_pos.mpr h
  let t := r / dist x p
  have ht : 0 ≤ t := div_nonneg hr hp.le
  have he : t * dist x p = r := div_mul_cancel₀ _ hp.ne'
  refine ⟨t • (x-p) + p, ?_, ?_⟩
  · rw [dist_eq_norm_sub, add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht, ← dist_eq_norm_sub, he]
  · rw [dist_eq_norm_sub, add_comm (t • (x-p)) p, ← sub_sub, show x - p - t • (x-p) = (1-t) • (x-p) by
      rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs, ← dist_eq_norm_sub]
    conv_lhs => rhs; rw [← abs_of_pos hp]
    rw [← abs_mul, sub_mul, one_mul, he]


variable {P : Finset (Cube k)} {base p z : Cube k} {U : Set (Cube k)}

set_option maxHeartbeats 1700000 in
private theorem near_annulus (hk : 0 < k) (hη : IsQ η)
    (hq : ∀ p ∈ P, RationalPoint p) {x : Cube k} (hx : RationalPoint x)
    (h : Annulus (P : Set (Cube k)) η U p z) :
    ∃ w, Annulus (P : Set (Cube k)) η U p w ∧ IsQ (dist x w) ∧
      ∀ y, Annulus (P : Set (Cube k)) η U p y → dist x w ≤ dist x y := by
  classical
  have hp := hq p (h.subset h.center)
  have hc := rational_dist hk hx hp
  let A := (P ×ˢ P).filter (fun t => t.1 ∈ U ∧ t.2 ∈ U)
  let B := (P ×ˢ P).filter (fun t => t.1 ∈ U ∧ t.2 ∉ U)
  have aMem (u v : Cube k) (hu : u ∈ U) (hv : v ∈ U) : (u,v) ∈ A :=
    mem_filter.mpr ⟨mem_product.mpr ⟨h.subset hu,h.subset hv⟩,hu,hv⟩
  obtain ⟨⟨a,b⟩,hab,ha⟩ := A.exists_max_image (fun t => dist t.1 t.2)
    ⟨_, aMem p p h.center h.center⟩
  obtain ⟨_,haU,hbU⟩ := mem_filter.mp hab
  have hl (u) (hu : u ∈ U) (v) (hv : v ∈ U) : 4*dist u v ≤ 4*dist a b :=
    mul_le_mul_of_nonneg_left (ha (u,v) (aMem u v hu hv)) (by norm_num)
  have hlo := h.inner a haU b hbU
  by_cases hin : dist x p ≤ 4*dist a b
  · obtain ⟨w,hw,he⟩ := radial hk p x (show 0 ≤ 4 * dist a b by positivity)
    refine ⟨w,⟨h.subset,h.center,?_,?_⟩,?_,?_⟩
    · intro u hu v hv
      rw [hw]
      exact hl u hu v hv
    · intro u hu v hv hnu
      rw [hw]
      exact le_trans (by linarith only [hlo] : 16*(4*dist a b) ≤ 16*dist z p)
        (h.outer u hu v hv hnu)
    · rw [he]
      exact (hc.sub ((show IsQ 4 from ⟨4,by norm_num⟩).mul
        (rational_dist hk (hq _ (h.subset haU)) (hq _ (h.subset hbU))))).abs
    · intro y hy
      rw [he,abs_of_nonpos (sub_nonpos.mpr hin)]
      linarith only [hy.inner a haU b hbU, dist_triangle y x p, dist_comm y x]
  have hmix : 4*dist a b ≤ dist x p := le_of_not_ge hin
  by_cases hout : ∀ u ∈ U, ∀ v ∈ (P : Set (Cube k)), v ∉ U →
      16 * dist x p ≤ η * dist u v
  · refine ⟨x,⟨h.subset,h.center,fun u hu v hv => (hl u hu v hv).trans hmix,hout⟩,?_,?_⟩
    · rw [dist_self]; exact ⟨0,by norm_num⟩
    · intro y _
      rw [dist_self]
      exact dist_nonneg
  push Not at hout
  obtain ⟨u,hu,v,hv,hvu,hlt⟩ := hout
  have bMem (u v : Cube k) (hu : u ∈ U) (hv : v ∈ (P : Set (Cube k)))
      (hvu : v ∉ U) : (u,v) ∈ B :=
    mem_filter.mpr ⟨mem_product.mpr ⟨h.subset hu,hv⟩,hu,hvu⟩
  obtain ⟨⟨c,d⟩,hcd,hmin⟩ := B.exists_min_image (fun t => η * dist t.1 t.2)
    ⟨_, bMem u v hu hv hvu⟩
  obtain ⟨hmem,hcU,hdU⟩ := mem_filter.mp hcd
  have hdP : d ∈ P := (mem_product.mp hmem).2
  have hhi := h.outer c hcU d hdP hdU
  have hr : 0 ≤ η*dist c d/16 := by linarith only [hhi,dist_nonneg (x:=z) (y:=p)]
  have hgap : η*dist c d/16 ≤ dist x p := by
    have hle : η*dist c d ≤ η*dist u v := hmin (u,v) (bMem u v hu hv hvu)
    linarith only [hle,hlt]
  obtain ⟨w,hw,he⟩ := radial hk p x hr
  refine ⟨w,⟨h.subset,h.center,?_,?_⟩,?_,?_⟩
  · intro s hs t ht
    rw [hw]
    linarith only [hhi, h.inner s hs t ht]
  · intro s hs t ht ht'
    have hle : η*dist c d ≤ η*dist s t := hmin (s,t) (bMem s t hs ht ht')
    linarith only [hw,hle]
  · rw [he]
    exact (hc.sub ((hη.mul (rational_dist hk (hq _ (h.subset hcU)) (hq _ hdP))).div
      ⟨16,by norm_num⟩)).abs
  · intro y hy
    rw [he, abs_of_nonneg (sub_nonneg.mpr hgap)]
    linarith only [hy.outer c hcU d hdP hdU, dist_triangle x y p]


private theorem inf_rational (hk : 0 < k) (h0 : 0 ≤ η) (hu : η ≤ 1)
    (hη : IsQ η) (hq : ∀ p ∈ P, RationalPoint p) (hb : base ∈ P)
    {x : Cube k} (hx : RationalPoint x) (i : Fin k) :
    IsQ (sInf {t : ℝ | ∃ z p, Assigned (P : Set (Cube k)) η base z p ∧
      t = p i + dist x z / (1-η/8)}) := by
  classical
  let C := {U : Set (Cube k) | ∃ z, Annulus (P : Set (Cube k)) η U (rep base U) z}
  have hfin : C.Finite := P.finite_toSet.powerset.subset (by
    rintro U ⟨z,hz⟩
    exact hz.subset)
  have hne : C.Nonempty := by
    obtain ⟨U,hp,h⟩ := assigned_fixed base h0 (P := (P:Set (Cube k))) (p := base) hb
    exact ⟨U,base,by rw [← hp]; exact h⟩
  let T := hfin.toFinset
  have hT : T.Nonempty := ⟨hne.choose,hfin.mem_toFinset.mpr hne.choose_spec⟩
  have data (U : Set (Cube k)) (hU : U ∈ T) :
      ∃ w, Annulus (P : Set (Cube k)) η U (rep base U) w ∧ IsQ (dist x w) ∧
        ∀ y, Annulus (P : Set (Cube k)) η U (rep base U) y → dist x w ≤ dist x y := by
    obtain ⟨z,hz⟩ := hfin.mem_toFinset.mp hU
    exact near_annulus hk hη hq hx hz
  let w (U : Set (Cube k)) := if h : U ∈ T then (data U h).choose else x
  have hw (U : Set (Cube k)) (hU : U ∈ T) :
      Annulus (P : Set (Cube k)) η U (rep base U) (w U) ∧ IsQ (dist x (w U)) ∧
        ∀ y, Annulus (P : Set (Cube k)) η U (rep base U) y → dist x (w U) ≤ dist x y := by
    rw [show w U = (data U hU).choose by simp only [w,dite_eq_left hU]]
    exact (data U hU).choose_spec
  let val (U : Set (Cube k)) := rep base U i + dist x (w U)/(1-η/8)
  obtain ⟨U,hU,hmin⟩ := T.exists_min_image val hT
  have hrep := (hw U hU).1
  have hleast : IsLeast {t : ℝ | ∃ z p, Assigned (P : Set (Cube k)) η base z p ∧
      t = p i + dist x z / (1-η/8)} (val U) := by
    refine ⟨⟨w U,rep base U,⟨U,rfl,hrep⟩,rfl⟩,?_⟩
    rintro t ⟨z,p,⟨V,hp,hV⟩,rfl⟩
    subst p
    have hm := hfin.mem_toFinset.mpr (show V ∈ C from ⟨z,hV⟩)
    exact (hmin V hm).trans (add_le_add le_rfl
      (div_le_div_of_nonneg_right ((hw V hm).2.2 z hV) (by linarith only [hu])))
  rw [hleast.csInf_eq]
  have hd : IsQ (1-η/8) := (show IsQ 1 from ⟨1,by norm_num⟩).sub (hη.div ⟨8,by norm_num⟩)
  exact (hq _ (hrep.subset hrep.center) i).add ((hw U hU).2.1.div hd)


/-- Rationality of the clipped McShane formula holds even though its
original definition takes an infimum over infinitely many real points. -/
theorem rational_extension (hk : 0 < k) (h0 : 0 ≤ η) (hu : η ≤ 1)
    (hη : IsQ η) (hq : ∀ p ∈ P, RationalPoint p) (hb : base ∈ P)
    (l r : Cube k) (hr : RationalPoint r)
    (bounds : ∀ p ∈ P, ∀ i, l i ≤ p i ∧ p i ≤ r i) :
    ∃ F : Cube k → Cube k, (∀ z i, l i ≤ F z i ∧ F z i ≤ r i) ∧
      (∀ z p, Assigned (P : Set (Cube k)) η base z p → F z = p) ∧
      (∀ x y, dist (F x) (F y) ≤ dist x y / (1 - η / 8)) ∧
      (∀ x, RationalPoint x → RationalPoint (F x)) := by
  let d := 1 - η / 8
  have hd : 0 < d := by unfold d; linarith only [hu]
  let S (x : Cube k) (i : Fin k) := {t : ℝ | ∃ z p, Assigned (P : Set (Cube k)) η base z p ∧
    t = p i + dist x z / d}
  have ne (x : Cube k) (i : Fin k) : (S x i).Nonempty :=
    ⟨_, base, base, assigned_fixed base h0 hb, rfl⟩
  have low (x : Cube k) (i : Fin k) : l i ∈ lowerBounds (S x i) := by
    rintro _ ⟨z,p,⟨U,_,h⟩,rfl⟩
    exact le_add_of_le_of_nonneg (bounds p (h.subset h.center) i).1
      (div_nonneg dist_nonneg hd.le)
  have step (x y : Cube k) (i : Fin k) : sInf (S x i) ≤ sInf (S y i) + dist x y / d := by
    apply sub_le_iff_le_add.mp
    apply le_csInf (ne y i)
    rintro _ ⟨z,p,h,rfl⟩
    have up : sInf (S x i) ≤ p i + dist x z / d :=
      csInf_le ⟨l i, low x i⟩ ⟨z,p,h,rfl⟩
    have htri := div_le_div_of_nonneg_right (dist_triangle x y z) hd.le
    rw [add_div] at htri
    linarith only [up,htri]
  let F (x : Cube k) (i : Fin k) := min (sInf (S x i)) (r i)
  have one (x y : Cube k) (i : Fin k) : F x i - F y i ≤ dist x y / d := by
    unfold F
    rcases le_total (sInf (S y i)) (r i) with hl|hr
    · rw [min_eq_left hl]
      exact sub_le_iff_le_add'.mpr ((min_le_left _ _).trans (step x y i))
    · rw [min_eq_right hr]
      exact (sub_nonpos.mpr (min_le_right _ _)).trans (div_nonneg dist_nonneg hd.le)
  refine ⟨F,?_,?_,?_,?_⟩
  · intro z i
    have hlr := le_trans (bounds base hb i).1 (bounds base hb i).2
    exact ⟨le_min (le_csInf (ne z i) (fun _ h => low z i h)) hlr, min_le_right _ _⟩
  · intro z p h
    have hp : p ∈ P := by
      obtain ⟨U,_,hh⟩ := h
      exact hh.subset hh.center
    funext i
    unfold F
    apply le_antisymm
    · apply (min_le_left _ _).trans
      apply csInf_le ⟨l i, low z i⟩
      exact ⟨z,p,h,by rw [dist_self, zero_div, add_zero]⟩
    · apply le_min _ (bounds p hp i).2
      apply le_csInf (ne z i)
      rintro _ ⟨w,q,g,rfl⟩
      have hi := dist_le_pi_dist p q i
      rw [Real.dist_eq] at hi
      have ht : p i - q i ≤ dist z w / d :=
        (le_abs_self _).trans (hi.trans (assigned_lipschitz h0 hu h g))
      linarith only [ht]
  · intro x y
    apply (dist_pi_le_iff (div_nonneg dist_nonneg hd.le)).mpr
    intro i
    rw [Real.dist_eq]
    exact abs_sub_le_iff.mpr ⟨one x y i, by rw [dist_comm]; exact one y x i⟩
  · intro x hx i
    exact (inf_rational hk h0 hu hη hq hb hx i).min (hr i)


theorem rational_decode {M N : ℕ} {b : ℝ} (hb : IsQ b)
    (hq : ∀ p ∈ P, RationalPoint p) (c : Code P M N) :
    RationalPoint (decode b c) := by
  intro i
  let j := FlowCube.top (dist c.1.val c.2.1.val) - (c.2.2.1.val : ℤ)
  have hj : IsQ ((2:ℝ)^j) := ⟨(2:ℚ)^j,by rw [Rat.cast_zpow, Rat.cast_ofNat]⟩
  have hN (t : ℕ) : IsQ (t:ℝ) := ⟨t,(Rat.cast_natCast _).symm⟩
  exact (hq _ c.1.property i).add (((hN _).sub (hN N)).mul (hb.mul hj))

/-- Rational terminal data have a rational finite support. The weights
and pair couplings below are real feasible solutions of a finite system
when restricted to a finite set of input labels. -/
theorem rational_support (hk : 0 < k) {ε : ℚ} (hε : 0 < ε) (hu : ε ≤ 1)
    (hp : P.Nonempty) (hpk : P.card ≤ k) (hq : ∀ p ∈ P, RationalPoint p)
    (l r : Cube k) (hr : RationalPoint r)
    (bounds : ∀ p ∈ P, ∀ i, l i ≤ p i ∧ p i ≤ r i) :
    ∃ S : Finset (Cube k), P ⊆ S ∧ (∀ s ∈ S, ∀ i, l i ≤ s i ∧ s i ≤ r i) ∧
      (∀ s ∈ S, RationalPoint s) ∧ S.card ≤ stateCount k ε ∧
      ∃ μ : Cube k → S → ℝ, (∀ x, ∑ s, μ x s = 1) ∧ (∀ x s, 0 ≤ μ x s) ∧
        (∀ p ∈ P, ∀ s : S, s.val ≠ p → μ p s = 0) ∧
        ∃ γ : Cube k → Cube k → S → S → ℝ, (∀ x y i j, 0 ≤ γ x y i j) ∧
          (∀ x y i, ∑ j, γ x y i j = μ x i) ∧ (∀ x y j, ∑ i, γ x y i j = μ y j) ∧
          (∀ x y, (∑ i, ∑ j, γ x y i j * dist i.val j.val) ≤ (1+(ε:ℝ)) * dist x y) := by
  classical
  let η : ℝ := ε
  have h0 : 0 < η := Rat.cast_pos.mpr hε
  have hη : η ≤ 1 := by unfold η; exact_mod_cast hu
  have hQ : IsQ η := ⟨ε,rfl⟩
  let base := hp.choose
  have hbase : base ∈ P := hp.choose_spec
  let b := η^2/(128*k)
  have hb : 0 < b := by unfold b; positivity
  have hbQ : IsQ b := by
    unfold b
    rw [pow_two]
    exact (hQ.mul hQ).div ((show IsQ 128 from ⟨128,by norm_num⟩).mul
      ⟨k,(Rat.cast_natCast _).symm⟩)
  let M := width ε
  let N := gridRadius k η
  have hM : 1024/η < (2:ℝ)^M := (width_ok hε hu).1
  have hN : 1/b + 1/2 ≤ (N:ℝ) := gridRadius_ok k η
  obtain ⟨F,hF,hassign,hLip,hFQ⟩ :=
    rational_extension hk h0.le hη hQ hq hbase l r hr bounds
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
  let Q (z : Cube k) := (lift z).choose
  have hPS : P ⊆ S := fun _ h => Finset.mem_union.mpr (Or.inl h)
  have hS (z) : F (Q z) ∈ S := (lift z).choose_spec.1
  have hfix (p) (h : p ∈ P) : F (Q p) = p := (lift p).choose_spec.2.2 h
  have hround (z) : ∀ p ∈ P, dist (Q z) z ≤ b * dist z p := (lift z).choose_spec.2.1
  obtain ⟨μ,hm,hn,hf,he⟩ := FlowSmooth.smooth h0 hη hk hp hPS hS hfix hround hLip
  refine ⟨S,hPS,?_,?_,?_,μ,hm,hn,hf,?_⟩
  · intro y hy i
    rcases mem_union.mp hy with hy | hy
    · exact bounds y hy i
    · obtain ⟨c, _, rfl⟩ := mem_image.mp hy
      exact hF _ i
  · intro y hy
    rcases mem_union.mp hy with hy | hy
    · exact hq y hy
    · obtain ⟨c,_,rfl⟩ := mem_image.mp hy
      exact hFQ _ (rational_decode hbQ hq c)
  · apply (Finset.card_union_le P codebook).trans
    apply Nat.add_le_add hpk
    apply Finset.card_image_le.trans
    simp only [card_univ, Code, Fintype.card_prod, Fintype.card_pi_const,
      Fintype.card_fin, Fintype.card_coe]
    exact Nat.mul_le_mul hpk (Nat.mul_le_mul hpk
      (Nat.mul_le_mul (width_ok hε hu).2 le_rfl))
  · have : Nonempty S := ⟨⟨base,hPS hbase⟩⟩
    have aux (x y : Cube k) :=
      coupling_of_estimate (cubePM S) _ _ ((1+η)*dist x y)
        (hm x) (hm y) (hn x) (hn y) (he x y)
    choose γ hγ using aux
    exact ⟨γ, fun x y => (hγ x y).1, fun x y => (hγ x y).2.1,
      fun x y => (hγ x y).2.2.1, fun x y => (hγ x y).2.2.2⟩

end RationalBox


#print axioms logFloor_spec
#print axioms topIndex_spec
#print axioms width_ok
#print axioms candidates_cover
#print axioms candidates_length
#print axioms candidates_bits
#print axioms rational_dist
#print axioms rational_extension
#print axioms rational_decode
#print axioms rational_support

end FlowRational
