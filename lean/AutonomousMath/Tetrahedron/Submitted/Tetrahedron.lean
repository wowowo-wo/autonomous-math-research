import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Join
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Homeomorph.Quotient
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

noncomputable section

abbrev E3 := EuclideanSpace ℝ (Fin 3)

def pt : Fin 10 → E3 := ![
  !₂[0,0,0], !₂[0,12,12], !₂[12,0,12], !₂[12,12,0],
  !₂[12,3,9], !₂[12,6,6], !₂[12,9,3], !₂[0,6,6],
  !₂[8,4,12], !₂[8,8,0]]

def tet : Fin 4 → E3 := ![pt 0,pt 1,pt 2,pt 3]

def faces : Fin 16 → Fin 3 → Fin 10 := ![
  ![0,2,4], ![0,5,9], ![5,9,6], ![1,6,5],
  ![2,4,8], ![0,7,2], ![7,8,2], ![0,7,9],
  ![0,4,5], ![3,6,9], ![1,3,6], ![1,5,8],
  ![8,5,4], ![7,1,8], ![1,7,3], ![7,9,3]]

def tri (i : Fin 16) (j : Fin 3) : E3 := pt (faces i j)

def color (i : Fin 16) : Bool := decide (i.val < 8)

def loopPt : Fin 8 → E3 := ![pt 0,pt 4,pt 8,pt 7,pt 9,pt 6,pt 1,pt 5]
def curve := ⋃ i : Fin 8, segment ℝ (loopPt i) (loopPt (i+1))
end

namespace Mesh
abbrev Idx := Fin 10
abbrev Cell := Finset Idx
abbrev Weight := ℤ × ℤ × ℤ × ℤ
def zpt : Idx → ℤ × ℤ × ℤ := ![(0,0,0),(0,12,12),(12,0,12),(12,12,0),(12,3,9),(12,6,6),(12,9,3),(0,6,6),(8,4,12),(8,8,0)]
def T : Fin 16 → Cell := ![{0,2,4},{0,5,9},{5,9,6},{1,6,5},{2,4,8},{0,7,2},{7,8,2},{0,7,9},{0,4,5},{3,6,9},{1,3,6},{1,5,8},{8,5,4},{7,1,8},{1,7,3},{7,9,3}]
def sepT : Fin 16 → Fin 16 → Weight := ![
![(0,0,0,0),(-1,-1,2,0),(-2,-2,0,31),(0,-2,0,9),(0,-1,-1,12),(1,0,-1,0),(1,-1,-2,12),(0,-2,1,0),(-1,-2,2,0),(-2,-2,0,31),(0,-2,0,12),(0,-2,0,7),(0,-1,0,3),(0,-2,0,7),(0,-2,0,9),(0,-2,0,9)],
![(0,2,-1,0),(0,0,0,0),(-2,-1,1,24),(-1,-2,-1,30),(-2,0,-2,38),(1,1,-2,0),(2,-2,-4,18),(1,-1,0,0),(0,1,-1,0),(-1,-1,1,16),(0,-2,0,17),(0,-1,-1,12),(-1,0,-1,18),(2,-2,-2,8),(2,-4,-2,20),(1,-2,-1,8)],
![(0,2,0,-9),(1,2,0,-24),(0,0,0,0),(0,-1,-1,12),(-2,0,-2,38),(2,0,-2,-6),(2,0,-2,-6),(1,0,0,-8),(0,1,0,-6),(-1,-2,2,24),(0,-1,0,9),(0,0,-1,6),(-1,0,-1,18),(2,-2,-2,8),(2,-4,-2,21),(1,-2,0,8)],
![(0,2,0,-9),(0,2,1,-18),(0,1,1,-12),(0,0,0,0),(-2,0,-2,38),(2,4,-2,-18),(2,4,-2,-18),(2,0,2,-20),(0,1,0,-6),(0,-1,1,6),(1,-2,2,0),(0,1,-1,0),(-1,0,-1,18),(1,2,-1,-12),(2,-2,3,-12),(2,-2,4,-15)],
![(0,1,1,-12),(0,-2,2,-6),(-2,-2,0,31),(0,-2,0,10),(0,0,0,0),(1,2,1,-24),(1,1,0,-12),(0,-2,2,-6),(0,-1,1,-6),(-2,-2,0,31),(0,-2,0,13),(0,-1,0,4),(1,-2,2,-24),(0,-1,0,4),(0,-2,0,10),(0,-2,0,10)],
![(-1,0,1,0),(-1,-1,2,0),(-2,-2,0,28),(-2,-4,-2,54),(-1,-2,-1,24),(0,0,0,0),(0,-1,-1,12),(0,-1,1,0),(-2,-2,3,0),(-2,-2,0,28),(0,-2,0,15),(-2,-4,-2,52),(-2,-4,-2,51),(0,-2,-1,18),(0,-1,0,6),(0,-1,0,6)],
![(-1,1,2,-12),(-2,-2,4,-6),(-2,-2,0,28),(-2,-4,-2,58),(-1,-1,0,12),(0,1,1,-12),(0,0,0,0),(0,0,1,-6),(-2,-2,4,-9),(-2,-2,0,28),(0,-2,0,15),(-1,-2,-1,28),(-1,-2,0,16),(1,-2,-2,24),(0,-1,0,6),(0,-1,0,6)],
![(-1,2,-1,0),(-1,1,0,0),(-1,-1,-1,16),(-2,-2,-2,40),(-2,-2,-2,40),(0,1,-1,0),(0,0,-1,6),(0,0,0,0),(-1,2,-1,0),(-1,-1,-1,16),(-2,-2,-2,40),(-2,-2,-2,40),(-2,-2,-2,40),(0,-1,-1,12),(-1,-1,-2,18),(-1,-2,-2,24)],
![(1,2,-2,0),(0,-1,1,0),(-1,-1,1,12),(0,-1,0,6),(0,0,-1,9),(2,2,-3,0),(2,-2,-4,21),(1,-2,1,0),(0,0,0,0),(-2,-2,2,28),(0,-2,0,15),(0,-2,-1,18),(0,-1,-1,12),(2,-2,-2,8),(2,-4,-2,18),(2,-4,-2,14)],
![(0,2,-2,-6),(0,1,0,-8),(1,2,-2,-24),(0,0,-1,3),(-2,0,-2,35),(0,2,-2,-6),(0,0,-2,9),(0,1,0,-8),(0,2,-2,-6),(0,0,0,0),(0,-1,-1,12),(0,0,-2,9),(-2,0,-2,33),(0,0,-2,9),(1,-2,-1,12),(1,-1,0,0)],
![(0,2,0,-12),(0,2,0,-17),(0,1,0,-9),(-1,2,-2,0),(-2,0,-2,35),(0,2,0,-15),(0,2,0,-15),(0,2,0,-17),(0,2,0,-15),(0,1,1,-12),(0,0,0,0),(-1,1,-2,12),(-2,0,-2,33),(0,2,-1,-12),(1,0,1,-12),(1,1,2,-24)],
![(0,2,0,-7),(0,0,1,-6),(-1,-1,1,12),(0,-1,1,0),(-1,0,-1,20),(2,4,0,-28),(1,2,0,-16),(2,0,2,-20),(-1,2,1,-6),(-2,-2,2,28),(0,-2,1,12),(0,0,0,0),(-2,1,-1,24),(1,1,0,-12),(1,-1,2,-12),(2,-2,4,-18)],
![(0,1,0,-3),(0,0,1,-6),(-1,-1,1,12),(0,-1,0,6),(-1,2,-2,24),(2,4,0,-28),(1,2,0,-16),(2,-2,0,-4),(0,1,1,-12),(-2,-2,2,28),(0,-2,0,15),(1,-2,0,0),(0,0,0,0),(1,-1,-1,8),(2,-2,0,-4),(2,-2,0,-4)],
![(-2,0,2,-4),(-2,0,2,-4),(-2,-2,0,28),(-1,-2,1,12),(-1,0,-1,20),(-1,1,2,-18),(-1,2,2,-24),(0,0,1,-6),(-2,0,2,-4),(-2,-2,0,28),(-1,-2,0,24),(-1,-1,0,12),(-1,0,0,8),(0,0,0,0),(0,-1,1,0),(0,0,1,-6)],
![(0,2,0,-9),(-2,4,0,-20),(-2,4,0,-20),(-2,2,-3,12),(-2,0,-2,32),(0,1,0,-6),(0,1,0,-6),(0,2,1,-18),(-2,4,-2,-6),(-1,2,1,-12),(-1,0,-1,12),(-1,1,-2,12),(-2,0,-2,30),(0,1,-1,0),(0,0,0,0),(0,1,1,-12)],
![(0,2,0,-9),(-1,2,0,-8),(-1,2,0,-8),(-2,-2,-4,51),(-2,0,-2,32),(0,1,0,-6),(0,0,-1,6),(1,2,2,-24),(-2,4,-2,-6),(-1,1,0,0),(-1,-1,-2,24),(-2,-2,-4,54),(-2,0,-2,30),(0,0,-1,6),(0,-1,-1,12),(0,0,0,0)]]
def S : Fin 8 → Cell := ![{0,4},{4,8},{8,7},{7,9},{9,6},{6,1},{1,5},{5,0}]
def sepS : Fin 8 → Fin 8 → Weight := ![
![(0,0,0,0),(0,-1,-1,12),(0,-2,0,7),(0,-2,0,9),(-2,-2,0,31),(0,-2,0,12),(0,-2,0,9),(-1,-1,2,0)],
![(0,-1,1,-6),(0,0,0,0),(0,-1,0,4),(0,-2,0,10),(-2,-2,0,31),(0,-2,0,13),(0,-2,0,10),(0,-2,2,-6)],
![(-2,0,2,-4),(-1,-1,0,12),(0,0,0,0),(0,-1,0,6),(-2,-2,0,28),(0,-2,0,15),(-2,-4,-2,58),(-2,0,2,-4)],
![(0,2,0,-9),(-2,-2,-2,40),(0,-1,-1,12),(0,0,0,0),(-1,-1,-1,16),(-2,-2,-2,40),(-2,-2,-2,40),(-2,4,-2,-6)],
![(0,2,-2,-6),(-2,0,-2,35),(0,0,-2,9),(0,1,0,-8),(0,0,0,0),(0,-1,-1,12),(0,0,-2,9),(0,2,-2,-6)],
![(0,2,0,-12),(-2,0,-2,35),(0,2,0,-15),(0,2,0,-17),(0,-1,1,6),(0,0,0,0),(-1,1,-2,12),(0,2,0,-15)],
![(0,2,0,-9),(-2,0,-2,38),(2,4,-2,-18),(2,0,2,-20),(-2,-2,2,28),(0,-2,1,12),(0,0,0,0),(0,0,1,-6)],
![(0,2,-1,0),(-2,0,-2,38),(2,-2,-2,8),(2,-4,-2,14),(-2,-2,2,28),(0,-2,0,15),(0,-1,-1,12),(0,0,0,0)]]
end Mesh

noncomputable section
namespace Mesh
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

def geom (a : Cell) := convexHull ℝ (pt '' (a : Set Idx))
def value (w : Weight) (x : E3) : ℝ :=
  w.1*x 0 + w.2.1*x 1 + w.2.2.1*x 2 + w.2.2.2
def score (w : Weight) (i : Idx) : ℤ :=
  w.1*(zpt i).1 + w.2.1*(zpt i).2.1 + w.2.2.1*(zpt i).2.2 + w.2.2.2

lemma score_eq (w : Weight) (i : Idx) : value w (pt i) = (score w i : ℝ) := by
  simp only [value, score, Int.cast_add, Int.cast_mul]
  fin_cases i <;> norm_num [pt, zpt] <;> first | left; rfl | right; rfl

lemma value_mix (w : Weight) (x y : E3) (a b : ℝ) (h : a+b=1) :
    value w (a • x + b • y) = a * value w x + b * value w y := by
  simp [value]
  linear_combination -(w.2.2.2 : ℝ) * h

abbrev ok (a b : Cell) (w : Weight) : Prop :=
  (∀ i ∈ a, 0 ≤ score w i ∧ (score w i = 0 → i ∈ b)) ∧
  (∀ i ∈ b, score w i ≤ 0)

theorem tCheck : ∀ i j, ok (T i) (T j) (sepT i j) := by decide +kernel
theorem sCheck : ∀ i j, ok (S i) (S j) (sepS i j) := by decide +kernel


lemma intersect (a b : Cell) (w : Weight) (h : ok a b w) :
    geom a ∩ geom b = geom (a ∩ b) := by
  let U : Set E3 := {x | 0 ≤ value w x ∧ (value w x = 0 → x ∈ geom (a ∩ b))}
  have sub : geom a ⊆ U := by
    apply convexHull_min
    · rintro _ ⟨i,hi,rfl⟩
      change i ∈ a at hi
      refine ⟨by rw [score_eq]; exact_mod_cast (h.1 i hi).1, fun hz => ?_⟩
      rw [score_eq] at hz
      exact subset_convexHull ℝ _ ⟨i, Finset.mem_inter.mpr
        ⟨hi,(h.1 i hi).2 (by exact_mod_cast hz)⟩,rfl⟩
    · intro x hx y hy u v hu hv huv
      have hx' := mul_nonneg hu hx.1
      have hy' := mul_nonneg hv hy.1
      refine ⟨by rw [value_mix w x y u v huv]; exact add_nonneg hx' hy', fun hz => ?_⟩
      rw [value_mix w x y u v huv] at hz
      rcases hu.eq_or_lt with h0|h0
      · have hv1 : v = 1 := by linarith
        simpa [← h0,hv1] using hy.2 (by simpa [← h0,hv1] using hz)
      rcases hv.eq_or_lt with h1|h1
      · have hu1 : u = 1 := by linarith
        simpa [← h1,hu1] using hx.2 (by simpa [← h1,hu1] using hz)
      exact convex_convexHull ℝ _ (hx.2 ((mul_eq_zero.mp
        (show u * value w x = 0 by linarith)).resolve_left h0.ne'))
        (hy.2 ((mul_eq_zero.mp (show v * value w y = 0 by linarith)).resolve_left h1.ne')) hu hv huv
  have sub' : geom b ⊆ {x | value w x ≤ 0} := by
    apply convexHull_min
    · rintro _ ⟨i,hi,rfl⟩
      change value w (pt i) ≤ 0
      rw [score_eq]
      exact_mod_cast h.2 i hi
    · intro x hx y hy u v hu hv huv
      change value w (u • x + v • y) ≤ 0
      rw [value_mix w x y u v huv]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hu hx) (mul_nonpos_of_nonneg_of_nonpos hv hy)
  apply Set.Subset.antisymm
  · rintro x ⟨hx,hy⟩
    exact (sub hx).2 (le_antisymm (sub' hy) (sub hx).1)
  · exact Set.subset_inter
      (convexHull_mono (Set.image_mono (show (↑(a ∩ b) : Set Idx) ⊆ ↑a from fun _ hi =>
        (Finset.mem_inter.mp hi).1)))
      (convexHull_mono (Set.image_mono (show (↑(a ∩ b) : Set Idx) ⊆ ↑b from fun _ hi =>
        (Finset.mem_inter.mp hi).2)))



lemma tRange (i : Fin 16) : Set.range (tri i) = pt '' (T i : Set Idx) := by
  have r : Set.range (tri i) = {tri i 0,tri i 1,tri i 2} := by
    ext x
    simp [Set.mem_range, Fin.exists_fin_succ, eq_comm]
  rw [r]
  fin_cases i <;> simp [tri,faces,T,Set.image_insert_eq]

lemma sRange (i : Fin 8) : ({loopPt i, loopPt (i+1)} : Set E3) = pt '' (S i : Set Idx) := by
  fin_cases i <;> simp [loopPt, S,Set.image_insert_eq]

lemma sSeg (i : Fin 8) : segment ℝ (loopPt i) (loopPt (i+1)) = geom (S i) := by
  rw [← convexHull_pair, sRange]
  rfl

lemma sInt : ∀ i j : Fin 8, i ≠ j →
    segment ℝ (loopPt i) (loopPt (i+1)) ∩ segment ℝ (loopPt j) (loopPt (j+1)) ⊆
    ({loopPt i, loopPt (i+1)} : Set E3) ∩ {loopPt j,loopPt (j+1)} := by
  intro i j h
  rw [sSeg,sSeg,sRange,sRange,intersect _ _ _ (sCheck i j)]
  have one : ∀ i j : Fin 8, i ≠ j → ∃ a : Idx, (S i ∩ S j) ⊆ ({a} : Cell) := by decide +kernel
  obtain ⟨a,ha⟩ := one i j h
  have hss : pt '' (↑(S i ∩ S j) : Set Idx) ⊆ ({pt a} : Set E3) := by
    rintro _ ⟨b,hb,rfl⟩
    rw [show b = a from Finset.mem_singleton.mp (ha hb)]
    exact Set.mem_singleton _
  have hc : Convex ℝ (pt '' (↑(S i ∩ S j) : Set Idx)) := by
    intro x hx y hy u v _ _ hu
    have he : x = y := Set.subsingleton_singleton (hss hx) (hss hy)
    rw [he, ← add_smul, hu, one_smul]
    exact hy
  unfold geom
  rw [hc.convexHull_eq,Finset.coe_inter]
  exact Set.image_inter_subset _ _ _

lemma tInter (i j : Fin 16) :
    convexHull ℝ (Set.range (tri i)) ∩ convexHull ℝ (Set.range (tri j)) = geom (T i ∩ T j) := by
  rw [tRange,tRange]
  exact intersect _ _ _ (tCheck i j)

lemma complex_ok (hi : Function.Injective pt) (i j : Fin 16) (h : i ≠ j) :
    Set.range (tri i) ≠ Set.range (tri j) ∧
    convexHull ℝ (Set.range (tri i)) ∩ convexHull ℝ (Set.range (tri j)) =
    convexHull ℝ (Set.range (tri i) ∩ Set.range (tri j)) := by
  rw [tInter,tRange,tRange]
  constructor
  · have td : ∀ i j, i ≠ j → T i ≠ T j := by decide +kernel
    intro hh
    apply td i j h
    exact Finset.coe_injective (Set.image_injective.mpr hi hh)
  · unfold geom
    rw [Finset.coe_inter, Set.image_inter hi]

lemma boundary :
    curve = {x | ∃ i j, color i ≠ color j ∧ x ∈
    convexHull ℝ (Set.range (tri i)) ∩ convexHull ℝ (Set.range (tri j))} := by
  have fwd : ∀ k : Fin 8, ∃ i j, color i ≠ color j ∧ S k = T i ∩ T j := by decide +kernel
  have bwd : ∀ i j, color i ≠ color j → ∃ k, (T i ∩ T j) ⊆ S k := by decide +kernel
  ext x
  simp only [curve,Set.mem_iUnion,Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨i,j,hij,he⟩ := fwd k
    refine ⟨i,j,hij,?_⟩
    rw [tInter, ← he, ← sSeg]
    exact hk
  · rintro ⟨i,j,hij,hx⟩
    obtain ⟨k,hk⟩ := bwd i j hij
    rw [tInter] at hx
    refine ⟨k,?_⟩
    rw [sSeg]
    exact convexHull_mono (Set.image_mono (Finset.coe_subset.mpr hk)) hx
end Mesh
end

noncomputable section
namespace Mesh

-- The projection to the first two coordinates has nonzero signed area on each piece.
private theorem proj_ind (v : Fin 3 → E3)
    (hd : (v 0 0 - v 2 0) * (v 1 1 - v 2 1) - (v 1 0 - v 2 0) * (v 0 1 - v 2 1) ≠ 0) :
    AffineIndependent ℝ v := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hs i
  rw [Finset.weightedVSub_eq_linear_combination _ hw, Fin.sum_univ_three] at hs
  rw [Fin.sum_univ_three] at hw
  have hx := congrArg (fun p : E3 => p 0) hs
  have hy := congrArg (fun p : E3 => p 1) hs
  change w 0 * v 0 0 + w 1 * v 1 0 + w 2 * v 2 0 = 0 at hx
  change w 0 * v 0 1 + w 1 * v 1 1 + w 2 * v 2 1 = 0 at hy
  have h0 : w 0 = 0 := by
    apply (mul_eq_zero.mp (show ((v 0 0 - v 2 0) * (v 1 1 - v 2 1) -
        (v 1 0 - v 2 0) * (v 0 1 - v 2 1)) * w 0 = 0 from ?_)).resolve_left hd
    linear_combination (v 1 1 - v 2 1) * (hx - v 2 0 * hw) - (v 1 0 - v 2 0) * (hy - v 2 1 * hw)
  have h1 : w 1 = 0 := by
    apply (mul_eq_zero.mp (show ((v 0 0 - v 2 0) * (v 1 1 - v 2 1) -
        (v 1 0 - v 2 0) * (v 0 1 - v 2 1)) * w 1 = 0 from ?_)).resolve_left hd
    linear_combination (v 0 0 - v 2 0) * (hy - v 2 1 * hw) - (v 0 1 - v 2 1) * (hx - v 2 0 * hw)
  have h2 : w 2 = 0 := by linear_combination hw - h0 - h1
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem tet_ind : AffineIndependent ℝ tet := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hs i
  rw [Finset.weightedVSub_eq_linear_combination _ hw, Fin.sum_univ_four] at hs
  rw [Fin.sum_univ_four] at hw
  have hx := congrArg (fun p : E3 => p 0) hs
  have hy := congrArg (fun p : E3 => p 1) hs
  have hz := congrArg (fun p : E3 => p 2) hs
  change w 0 * 0 + w 1 * 0 + w 2 * 12 + w 3 * 12 = 0 at hx
  change w 0 * 0 + w 1 * 12 + w 2 * 0 + w 3 * 12 = 0 at hy
  change w 0 * 0 + w 1 * 12 + w 2 * 12 + w 3 * 0 = 0 at hz
  fin_cases i
  · change w 0 = 0
    linarith only [hw, hx, hy, hz]
  · change w 1 = 0
    linarith only [hx, hy, hz]
  · change w 2 = 0
    linarith only [hx, hy, hz]
  · change w 3 = 0
    linarith only [hx, hy, hz]

set_option maxHeartbeats 1200000 in
theorem tri_ind (i : Fin 16) : AffineIndependent ℝ (tri i) := by
  apply proj_ind
  fin_cases i
  · change (0 - 12 : ℝ) * (0 - 3) - (12 - 12) * (0 - 3) ≠ 0
    norm_num
  · change (0 - 8 : ℝ) * (6 - 8) - (12 - 8) * (0 - 8) ≠ 0
    norm_num
  · change (12 - 12 : ℝ) * (8 - 9) - (8 - 12) * (6 - 9) ≠ 0
    norm_num
  · change (0 - 12 : ℝ) * (9 - 6) - (12 - 12) * (12 - 6) ≠ 0
    norm_num
  · change (12 - 8 : ℝ) * (3 - 4) - (12 - 8) * (0 - 4) ≠ 0
    norm_num
  · change (0 - 12 : ℝ) * (6 - 0) - (0 - 12) * (0 - 0) ≠ 0
    norm_num
  · change (0 - 12 : ℝ) * (4 - 0) - (8 - 12) * (6 - 0) ≠ 0
    norm_num
  · change (0 - 8 : ℝ) * (6 - 8) - (0 - 8) * (0 - 8) ≠ 0
    norm_num
  · change (0 - 12 : ℝ) * (3 - 6) - (12 - 12) * (0 - 6) ≠ 0
    norm_num
  · change (12 - 8 : ℝ) * (9 - 8) - (12 - 8) * (12 - 8) ≠ 0
    norm_num
  · change (0 - 12 : ℝ) * (12 - 9) - (12 - 12) * (12 - 9) ≠ 0
    norm_num
  · change (0 - 8 : ℝ) * (6 - 4) - (12 - 8) * (12 - 4) ≠ 0
    norm_num
  · change (8 - 12 : ℝ) * (6 - 3) - (12 - 12) * (4 - 3) ≠ 0
    norm_num
  · change (0 - 8 : ℝ) * (12 - 4) - (0 - 8) * (6 - 4) ≠ 0
    norm_num
  · change (0 - 12 : ℝ) * (6 - 12) - (0 - 12) * (12 - 12) ≠ 0
    norm_num
  · change (0 - 12 : ℝ) * (8 - 12) - (8 - 12) * (6 - 12) ≠ 0
    norm_num

private def proj_code : Fin 10 → ℕ := ![0,192,12,204,60,108,156,96,72,136]

private theorem proj_code_eq (i : Fin 10) : pt i 0 + 16 * pt i 1 = (proj_code i : ℝ) := by
  fin_cases i
  · change (0 : ℝ) + 16 * 0 = ((0 : ℕ) : ℝ)
    norm_num
  · change (0 : ℝ) + 16 * 12 = ((192 : ℕ) : ℝ)
    norm_num
  · change (12 : ℝ) + 16 * 0 = ((12 : ℕ) : ℝ)
    norm_num
  · change (12 : ℝ) + 16 * 12 = ((204 : ℕ) : ℝ)
    norm_num
  · change (12 : ℝ) + 16 * 3 = ((60 : ℕ) : ℝ)
    norm_num
  · change (12 : ℝ) + 16 * 6 = ((108 : ℕ) : ℝ)
    norm_num
  · change (12 : ℝ) + 16 * 9 = ((156 : ℕ) : ℝ)
    norm_num
  · change (0 : ℝ) + 16 * 6 = ((96 : ℕ) : ℝ)
    norm_num
  · change (8 : ℝ) + 16 * 4 = ((72 : ℕ) : ℝ)
    norm_num
  · change (8 : ℝ) + 16 * 8 = ((136 : ℕ) : ℝ)
    norm_num

theorem pt_inj : Function.Injective pt := by
  have hj : ∀ i j : Fin 10, proj_code i = proj_code j → i = j := by decide
  intro i j h
  apply hj i j
  apply Nat.cast_injective (R := ℝ)
  rw [← proj_code_eq, ← proj_code_eq, h]

private def proj_loop : Fin 8 → Fin 10 := ![0,4,8,7,9,6,1,5]

theorem loop_inj : Function.Injective loopPt := by
  have he : ∀ i, loopPt i = pt (proj_loop i) := by intro i; fin_cases i <;> rfl
  have hj : ∀ i j : Fin 8, proj_loop i = proj_loop j → i = j := by decide
  intro i j h
  rw [he, he] at h
  exact hj i j (pt_inj h)

set_option maxHeartbeats 1200000 in
private theorem proj_excluded (x : E3)
    (hx : x 0 = 12 ∧ x 1 = 0 ∨ x 0 = 12 ∧ x 1 = 12 ∨ x 0 = 0 ∧ x 1 = 3) : x ∉ curve := by
  intro h
  obtain ⟨i, a, b, ha, hb, hab, hs⟩ := Set.mem_iUnion.mp h
  have h0 := congrArg (fun y : E3 => y 0) hs
  have h1 := congrArg (fun y : E3 => y 1) hs
  fin_cases i
  · change a * 0 + b * 12 = x 0 at h0
    change a * 0 + b * 3 = x 1 at h1
    rcases hx with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> linarith only [ha, hb, hab, h0, h1, hx, hy]
  · change a * 12 + b * 8 = x 0 at h0
    change a * 3 + b * 4 = x 1 at h1
    rcases hx with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> linarith only [ha, hb, hab, h0, h1, hx, hy]
  · change a * 8 + b * 0 = x 0 at h0
    change a * 4 + b * 6 = x 1 at h1
    rcases hx with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> linarith only [ha, hb, hab, h0, h1, hx, hy]
  · change a * 0 + b * 8 = x 0 at h0
    change a * 6 + b * 8 = x 1 at h1
    rcases hx with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> linarith only [ha, hb, hab, h0, h1, hx, hy]
  · change a * 8 + b * 12 = x 0 at h0
    change a * 8 + b * 9 = x 1 at h1
    rcases hx with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> linarith only [ha, hb, hab, h0, h1, hx, hy]
  · change a * 12 + b * 0 = x 0 at h0
    change a * 9 + b * 12 = x 1 at h1
    rcases hx with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> linarith only [ha, hb, hab, h0, h1, hx, hy]
  · change a * 0 + b * 12 = x 0 at h0
    change a * 12 + b * 6 = x 1 at h1
    rcases hx with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> linarith only [ha, hb, hab, h0, h1, hx, hy]
  · change a * 12 + b * 0 = x 0 at h0
    change a * 6 + b * 0 = x 1 at h1
    rcases hx with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> linarith only [ha, hb, hab, h0, h1, hx, hy]

theorem vertices : Set.range tet ∩ curve = {tet 0, tet 1} := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨i, rfl⟩, h⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (proj_excluded (tet 2) (Or.inl ⟨rfl,rfl⟩) h).elim
    · exact (proj_excluded (tet 3) (Or.inr (Or.inl ⟨rfl,rfl⟩)) h).elim
  · rintro (rfl | rfl)
    · exact ⟨Set.mem_range_self _, Set.mem_iUnion.mpr
        ⟨0, left_mem_segment ℝ (loopPt 0) (loopPt (0+1))⟩⟩
    · exact ⟨Set.mem_range_self _, Set.mem_iUnion.mpr
        ⟨6, left_mem_segment ℝ (loopPt 6) (loopPt (6+1))⟩⟩

theorem missed : ¬ segment ℝ (tet 0) (tet 1) ⊆ curve := by
  intro h
  apply proj_excluded !₂[0,3,3] (Or.inr (Or.inr ⟨rfl,rfl⟩))
  apply h
  refine ⟨3/4, 1/4, by norm_num, by norm_num, by norm_num, ?_⟩
  ext j
  fin_cases j
  · change (3/4 : ℝ)*0 + (1/4 : ℝ)*0 = 0
    norm_num
  · change (3/4 : ℝ)*0 + (1/4 : ℝ)*12 = 3
    norm_num
  · change (3/4 : ℝ)*0 + (1/4 : ℝ)*12 = 3
    norm_num

end Mesh
end

section
open Set

noncomputable section

-- Facets of a full simplex are exactly the zero loci of its barycentric coordinates.
private theorem cover_frontier_basis (b : AffineBasis (Fin 4) ℝ E3) :
    frontier (convexHull ℝ (range b)) =
      ⋃ i : Fin 4, convexHull ℝ (b '' {j | j ≠ i}) := by
  rw [frontier, ((finite_range b).isClosed_convexHull ℝ).closure_eq, b.interior_convexHull]
  ext x
  rw [mem_sdiff, mem_ofPred_eq, mem_iUnion]
  constructor
  · rintro ⟨hx, hn⟩
    rw [b.convexHull_eq_nonneg_coord, mem_ofPred_eq] at hx
    push Not at hn
    obtain ⟨i, hi⟩ := hn
    have hz := le_antisymm hi (hx i)
    refine ⟨i, ?_⟩
    have hsum : ∑ j ∈ Finset.univ.erase i, b.coord j x = 1 := by
      simpa only [hz, add_zero, b.sum_coord_apply_eq_one] using
        Finset.sum_erase_add (Finset.univ : Finset (Fin 4)) (fun j ↦ b.coord j x) (Finset.mem_univ i)
    have hvec : ∑ j ∈ Finset.univ.erase i, b.coord j x • b j = x := by
      simpa only [hz, zero_smul, add_zero, b.linear_combination_coord_eq_self] using
        Finset.sum_erase_add (Finset.univ : Finset (Fin 4)) (fun j ↦ b.coord j x • b j) (Finset.mem_univ i)
    have hm : ∀ j ∈ Finset.univ.erase i, b j ∈ convexHull ℝ (b '' {k | k ≠ i}) :=
      fun j hj ↦ subset_convexHull ℝ _ (mem_image_of_mem b (Finset.mem_erase.mp hj).1)
    exact hvec ▸ (convex_convexHull ℝ _).sum_mem (fun j _ ↦ hx j) hsum hm
  · rintro ⟨i, hi⟩
    refine ⟨convexHull_mono (image_subset_range _ _) hi, ?_⟩
    have hz : convexHull ℝ (b '' {j | j ≠ i}) ⊆ b.coord i ⁻¹' ({0} : Set ℝ) := by
      refine convexHull_min ?_ ((convex_singleton (0 : ℝ) (𝕜 := ℝ)).affine_preimage (b.coord i))
      rintro _ ⟨j, hj, rfl⟩
      exact b.coord_apply_ne (Ne.symm hj)
    intro h
    exact (h i).ne' (hz hi)

private def cv (i j k : Fin 10) := convexHull ℝ ({pt i, pt j, pt k} : Set E3)

private theorem cover_original (h : AffineIndependent ℝ tet) :
    frontier (convexHull ℝ (range tet)) =
    cv 1 2 3 ∪ (cv 0 2 3 ∪ (cv 0 1 3 ∪ cv 0 1 2)) := by
  let b : AffineBasis (Fin 4) ℝ E3 :=
    ⟨tet, h, h.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)⟩
  change frontier (convexHull ℝ (range b)) = _
  rw [cover_frontier_basis]
  change (⋃ i : Fin 4, convexHull ℝ (tet '' {j | j ≠ i})) = _
  have h0 : ({j : Fin 4 | j ≠ 0}) = {1,2,3} := by ext j; fin_cases j <;> decide
  have h1 : ({j : Fin 4 | j ≠ 1}) = {0,2,3} := by ext j; fin_cases j <;> decide
  have h2 : ({j : Fin 4 | j ≠ 2}) = {0,1,3} := by ext j; fin_cases j <;> decide
  have h3 : ({j : Fin 4 | j ≠ 3}) = {0,1,2} := by ext j; fin_cases j <;> decide
  have h4 (f : Fin 4 → Set E3) : (⋃ i, f i) = f 0 ∪ (f 1 ∪ (f 2 ∪ f 3)) := by
    ext x
    simp [Fin.exists_fin_succ]
  rw [h4, h0, h1, h2, h3]
  simp only [Set.image_insert_eq, Set.image_singleton]
  rfl

private theorem cv_split {i j k l : Fin 10} (hl : pt l ∈ segment ℝ (pt j) (pt k)) :
    cv i j k = cv i j l ∪ cv i l k := by
  rw [segment_eq_image_lineMap] at hl
  obtain ⟨t, ht, he⟩ := hl
  have hs : segment ℝ (pt j) (pt k) = segment ℝ (pt j) (pt l) ∪ segment ℝ (pt l) (pt k) := by
    rw [segment_eq_image_lineMap ℝ (pt j) (pt k), ← Icc_union_Icc_eq_Icc ht.1 ht.2,
      Set.image_union, ← segment_eq_Icc ht.1, ← segment_eq_Icc ht.2, image_segment,
      image_segment, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, he]
  unfold cv
  rw [← convexJoin_singleton_segment, hs, convexJoin_union_right, convexJoin_singleton_segment,
    convexJoin_singleton_segment]

private theorem cv_perm (i j k : Fin 10) : cv i j k = cv j i k := by
  unfold cv
  rw [Set.insert_comm]

private theorem cv_swap (i j k : Fin 10) : cv i j k = cv i k j := by
  unfold cv
  rw [Set.pair_comm (pt j) (pt k)]

private theorem cv_rot (i j k : Fin 10) : cv i j k = cv k i j := by
  rw [cv_swap, cv_perm i k]

private theorem cv_reverse (i j k : Fin 10) : cv i j k = cv k j i := by
  rw [cv_rot, cv_swap k]

private theorem cv_Q : pt 5 ∈ segment ℝ (pt 2) (pt 3) := by
  refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
  ext j
  fin_cases j
  · change (1/2 : ℝ) * 12 + (1/2 : ℝ) * 12 = 12
    norm_num
  · change (1/2 : ℝ) * 0 + (1/2 : ℝ) * 12 = 6
    norm_num
  · change (1/2 : ℝ) * 12 + (1/2 : ℝ) * 0 = 6
    norm_num

private theorem cv_P : pt 4 ∈ segment ℝ (pt 2) (pt 5) := by
  refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
  ext j
  fin_cases j
  · change (1/2 : ℝ) * 12 + (1/2 : ℝ) * 12 = 12
    norm_num
  · change (1/2 : ℝ) * 0 + (1/2 : ℝ) * 6 = 3
    norm_num
  · change (1/2 : ℝ) * 12 + (1/2 : ℝ) * 6 = 9
    norm_num

private theorem cv_R : pt 6 ∈ segment ℝ (pt 5) (pt 3) := by
  refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
  ext j
  fin_cases j
  · change (1/2 : ℝ) * 12 + (1/2 : ℝ) * 12 = 12
    norm_num
  · change (1/2 : ℝ) * 6 + (1/2 : ℝ) * 12 = 9
    norm_num
  · change (1/2 : ℝ) * 6 + (1/2 : ℝ) * 0 = 3
    norm_num

private theorem cv_U : pt 7 ∈ segment ℝ (pt 0) (pt 1) := by
  refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
  ext j
  fin_cases j
  · change (1/2 : ℝ) * 0 + (1/2 : ℝ) * 0 = 0
    norm_num
  · change (1/2 : ℝ) * 0 + (1/2 : ℝ) * 12 = 6
    norm_num
  · change (1/2 : ℝ) * 0 + (1/2 : ℝ) * 12 = 6
    norm_num

private theorem cv_V : pt 8 ∈ segment ℝ (pt 1) (pt 2) := by
  refine ⟨1/3, 2/3, by norm_num, by norm_num, by norm_num, ?_⟩
  ext j
  fin_cases j
  · change (1/3 : ℝ) * 0 + (2/3 : ℝ) * 12 = 8
    norm_num
  · change (1/3 : ℝ) * 12 + (2/3 : ℝ) * 0 = 4
    norm_num
  · change (1/3 : ℝ) * 12 + (2/3 : ℝ) * 12 = 12
    norm_num

private theorem cv_W : pt 9 ∈ segment ℝ (pt 0) (pt 3) := by
  refine ⟨1/3, 2/3, by norm_num, by norm_num, by norm_num, ?_⟩
  ext j
  fin_cases j
  · change (1/3 : ℝ) * 0 + (2/3 : ℝ) * 12 = 8
    norm_num
  · change (1/3 : ℝ) * 0 + (2/3 : ℝ) * 12 = 8
    norm_num
  · change (1/3 : ℝ) * 0 + (2/3 : ℝ) * 0 = 0
    norm_num

private theorem cv_ACD :
    cv 0 2 3 = (cv 0 2 4 ∪ cv 0 4 5) ∪ (cv 0 5 9 ∪ (cv 5 9 6 ∪ cv 3 6 9)) := by
  rw [cv_split (i := 0) cv_Q, cv_split (i := 0) cv_P, cv_perm 0 5 3, cv_split (i := 5) cv_W,
    cv_perm 5 0 9, cv_perm 5 9 3, cv_split (i := 9) cv_R, cv_perm 9 5 6, cv_reverse 9 6 3]

private theorem cv_BCD :
    cv 1 2 3 = (cv 1 5 8 ∪ (cv 2 4 8 ∪ cv 8 5 4)) ∪ (cv 1 6 5 ∪ cv 1 3 6) := by
  rw [cv_split (i := 1) cv_Q, cv_split (i := 1) cv_R, cv_swap 1 5 6,
    cv_swap 1 6 3, cv_rot 1 2 5, cv_split (i := 5) cv_V, cv_perm 5 1 8,
    cv_perm 5 8 2, cv_swap 8 5 2, cv_split (i := 8) cv_P,
    cv_perm 8 2 4, cv_swap 2 8 4, cv_swap 8 4 5]

private theorem cv_ABC : cv 0 1 2 = cv 0 7 2 ∪ (cv 7 1 8 ∪ cv 7 8 2) := by
  rw [cv_rot 0 1 2, cv_split (i := 2) cv_U, cv_perm 2 0 7, cv_swap 0 2 7, cv_perm 2 7 1,
    cv_swap 7 2 1, cv_split (i := 7) cv_V]

private theorem cv_ABD : cv 0 1 3 = (cv 0 7 9 ∪ cv 7 9 3) ∪ cv 1 7 3 := by
  rw [cv_rot 0 1 3, cv_split (i := 3) cv_U, cv_reverse 3 0 7, cv_split (i := 7) cv_W,
    cv_perm 7 0 9, cv_reverse 3 7 1]

private theorem cv_16 (f : Fin 16 → Set E3) :
    (⋃ i, f i) = f 0 ∪ (f 1 ∪ (f 2 ∪ (f 3 ∪ (f 4 ∪ (f 5 ∪ (f 6 ∪ (f 7 ∪ (f 8 ∪
       (f 9 ∪ (f 10 ∪ (f 11 ∪ (f 12 ∪ (f 13 ∪ (f 14 ∪ f 15)))))))))))))) := by
  ext x
  simp [Fin.exists_fin_succ]

private theorem cv_tri (i : Fin 16) : convexHull ℝ (range (tri i)) =
    cv (faces i 0) (faces i 1) (faces i 2) := by
  have h (f : Fin 3 → E3) : range f = {f 0, f 1, f 2} := by
    ext x
    simp [Set.mem_range, Fin.exists_fin_succ, eq_comm]
  rw [h]
  rfl

theorem tet_cover (h : AffineIndependent ℝ tet) :
    (⋃ i : Fin 16, convexHull ℝ (Set.range (tri i))) =
      frontier (convexHull ℝ (Set.range tet)) := by
  rw [cover_original h, cv_ACD, cv_BCD, cv_ABC, cv_ABD, cv_16]
  simp only [cv_tri]
  change cv 0 2 4 ∪ (cv 0 5 9 ∪ (cv 5 9 6 ∪ (cv 1 6 5 ∪ (cv 2 4 8 ∪
    (cv 0 7 2 ∪ (cv 7 8 2 ∪ (cv 0 7 9 ∪ (cv 0 4 5 ∪ (cv 3 6 9 ∪ (cv 1 3 6 ∪
    (cv 1 5 8 ∪ (cv 8 5 4 ∪ (cv 7 1 8 ∪ (cv 1 7 3 ∪ cv 7 9 3)))))))))))))) = _
  ac_rfl

end
end

section
theorem polygonCircle (v : Fin 8 → EuclideanSpace ℝ (Fin 3)) (inject : Function.Injective v)
    (h : ∀ i j : Fin 8, i ≠ j →
      segment ℝ (v i) (v (i+1)) ∩ segment ℝ (v j) (v (j+1)) ⊆
      ({v i, v (i+1)} : Set _) ∩ {v j, v (j+1)}) :
    Nonempty ((⋃ i : Fin 8, segment ℝ (v i) (v (i+1))) ≃ₜ Metric.sphere (0 : ℂ) 1) := by
  let _ : Fact (0 < (8 : ℝ)) := ⟨by norm_num⟩
  let P := ⋃ i : Fin 8, segment ℝ (v i) (v (i+1))
  let L (i : Fin 8) := Path.segment (v i) (v (i+1))
  have ran (i : Fin 8) : Set.range (L i) = segment ℝ (v i) (v (i+1)) :=
    Path.range_segment _ _
  have mem (i : Fin 8) (t : unitInterval) : L i t ∈ segment ℝ (v i) (v (i+1)) :=
    by rw [← ran i]; exact Set.mem_range_self t
  have inj (i : Fin 8) : Function.Injective (L i) :=
    Path.segment_injective_of_ne (inject.ne ((by decide : ∀ j : Fin 8, j ≠ j + 1) i))
  let F : Fin 8 × unitInterval → P :=
    fun p => ⟨L p.1 p.2, Set.mem_iUnion.mpr ⟨p.1, mem p.1 p.2⟩⟩
  have fc : Continuous F := by
    apply continuous_prod_of_discrete_left.mpr
    intro i
    exact (L i).continuous.subtype_mk _
  have fs : Function.Surjective F := by
    rintro ⟨y, hy⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
    rw [← ran i] at hi
    obtain ⟨t, rfl⟩ := hi
    exact ⟨(i, t), rfl⟩
  let G : Fin 8 × unitInterval → AddCircle (8 : ℝ) :=
    fun p => ((p.1.val : ℝ) + p.2.val : ℝ)
  have gc : Continuous G := by
    apply continuous_prod_of_discrete_left.mpr
    intro i
    exact (AddCircle.continuous_mk' (8 : ℝ)).comp
      ((continuous_const (y := (i.val : ℝ))).add continuous_subtype_val)
  have gs : Function.Surjective G := by
    intro z
    obtain ⟨x, hx, he⟩ := AddCircle.eq_coe_Ico z
    have hi : ⌊x⌋₊ < 8 := (Nat.floor_lt hx.1).mpr (by norm_num; exact hx.2)
    let t : unitInterval :=
      ⟨x - ⌊x⌋₊, sub_nonneg.mpr (Nat.floor_le hx.1), by linarith [Nat.lt_floor_add_one x]⟩
    refine ⟨(⟨⌊x⌋₊, hi⟩, t), ?_⟩
    change (((⌊x⌋₊ : ℝ) + (x - ⌊x⌋₊) : ℝ) : AddCircle (8 : ℝ)) = z
    rw [add_comm (⌊x⌋₊ : ℝ), sub_add_cancel, he]
  have edge (i : Fin 8) : G (i, 1) = G (i + 1, 0) := by
    change (((i.val : ℝ) + 1 : ℝ) : AddCircle (8 : ℝ)) =
      ((((i + 1).val : ℝ) + 0 : ℝ) : AddCircle (8 : ℝ))
    rw [add_zero]
    by_cases hi : i.val + 1 < 8
    · rw [Fin.val_add_one_of_lt' hi, Nat.cast_add, Nat.cast_one]
    · have hi' : i = 7 := Fin.ext (by change i.val = 7; omega)
      subst i
      change (((7 : ℕ) + 1 : ℝ) : AddCircle (8 : ℝ)) =
        (((0 : ℕ) : ℝ) : AddCircle (8 : ℝ))
      norm_num
  have endpoint (i : Fin 8) (s : unitInterval) (k : Fin 8)
      (hk : v k = L i s) (hm : L i s ∈ ({v i, v (i+1)} : Set _)) :
      G (i,s) = G (k,0) := by
    rcases (show L i s = v i ∨ L i s = v (i+1) from hm) with h0 | h1
    · have hk' := inject (hk.trans h0)
      have hs := inj i (h0.trans (L i).source.symm)
      rw [hs, hk']
    · have hk' := inject (hk.trans h1)
      have hs := inj i (h1.trans (L i).target.symm)
      rw [hs, hk', edge]
  have forward (p q : Fin 8 × unitInterval) (he : F p = F q) : G p = G q := by
    obtain ⟨i,s⟩ := p
    obtain ⟨j,t⟩ := q
    have he' : L i s = L j t := congrArg Subtype.val he
    by_cases hij : i = j
    · subst j
      rw [inj i he']
    have hm := h i j hij (show L i s ∈ segment ℝ (v i) (v (i+1)) ∩ segment ℝ (v j) (v (j+1)) from ⟨mem i s, he'.symm ▸ mem j t⟩)
    obtain ⟨k, hk⟩ : ∃ k, v k = L i s := by
      rcases (show L i s = v i ∨ L i s = v (i+1) from hm.1) with hi | hi
      · exact ⟨i, hi.symm⟩
      · exact ⟨i+1, hi.symm⟩
    exact (endpoint i s k hk hm.1).trans (endpoint j t k (hk.trans he') (he' ▸ hm.2)).symm
  have normal (p : Fin 8 × unitInterval) :
      ∃ q : Fin 8 × unitInterval, q.2.val < 1 ∧ F p = F q ∧ G p = G q := by
    obtain ⟨i,s⟩ := p
    rcases lt_or_eq_of_le s.property.2 with hs | hs
    · exact ⟨(i,s), hs, rfl, rfl⟩
    have hs' : s = 1 := Subtype.ext hs
    subst s
    refine ⟨(i+1,0), zero_lt_one, Subtype.ext ?_, edge i⟩
    exact (L i).target.trans (L (i+1)).source.symm
  let x (p : Fin 8 × unitInterval) : ℝ := p.1.val + p.2.val
  have bounds (p : Fin 8 × unitInterval) (h1 : p.2.val < 1) :
      x p ∈ Set.Ico 0 ((0:ℝ) + 8) ∧ ⌊x p⌋₊ = p.1.val := by
    have h0 := p.2.property.1
    have h7 : (p.1.val : ℝ) ≤ 7 := by exact_mod_cast (show p.1.val ≤ 7 by omega)
    have hx : 0 ≤ x p := add_nonneg (Nat.cast_nonneg _) h0
    refine ⟨⟨hx, ?_⟩, (Nat.floor_eq_iff hx).mpr ⟨?_, ?_⟩⟩ <;> dsimp [x] <;> linarith
  have backward (p q : Fin 8 × unitInterval) (he : G p = G q) : F p = F q := by
    obtain ⟨a, ha, hpa, hga⟩ := normal p
    obtain ⟨b, hb, hqb, hgb⟩ := normal q
    obtain ⟨ha', hf⟩ := bounds a ha
    obtain ⟨hb', hf'⟩ := bounds b hb
    have hx : x a = x b := (AddCircle.coe_eq_coe_iff_of_mem_Ico
      (p := (8:ℝ)) (a := 0) ha' hb').mp (hga.symm.trans (he.trans hgb))
    have hi : a.1.val = b.1.val := by rw [← hf, ← hf', hx]
    have ht : a.2.val = b.2.val := by
      dsimp [x] at hx
      rw [hi] at hx
      exact add_left_cancel hx
    have hab : a = b := Prod.ext (Fin.ext hi) (Subtype.ext ht)
    rw [hpa, hqb, hab]
  have qf := Topology.IsQuotientMap.of_surjective_continuous fs fc
  have qg := Topology.IsQuotientMap.of_surjective_continuous gs gc
  let e := Homeomorph.Quotient.congrRight (r := Setoid.ker F) (r' := Setoid.ker G)
    (fun p q => ⟨forward p q, backward p q⟩)
  let ef := Topology.IsQuotientMap.homeomorph (f := ⟨F, fc⟩) qf
  let eg := Topology.IsQuotientMap.homeomorph (f := ⟨G, gc⟩) qg
  exact ⟨((ef.symm.trans e).trans eg).trans
    (AddCircle.homeomorphCircle (T := (8:ℝ)) (by norm_num))⟩
end

section
noncomputable section
open Real

namespace AngleCheck

private def a (q : ℝ) := arccos (√q)

private lemma a0 : a 0 = π / 2 := by simp [a]
private lemma a4 : a (1/4) = π / 3 := by
  unfold a
  apply arccos_eq_of_eq_cos (by positivity) (by linarith [pi_pos])
  rw [cos_pi_div_three]
  exact (sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)

private lemma compl (x y : ℝ) (hx : 0 ≤ x) (_hy : 0 ≤ y) (hs : x + y = 1) :
    a x + a y = π / 2 := by
  have ey : y = 1 - x := by linarith
  have he : a y = π / 2 - a x := by
    unfold a
    apply arccos_eq_of_eq_cos
    · exact sub_nonneg.mpr (arccos_le_pi_div_two.mpr (sqrt_nonneg _))
    · linarith [arccos_nonneg (√x), pi_pos]
    · rw [cos_pi_div_two_sub, sin_arccos, sq_sqrt hx, ey]
  linarith

private lemma a34 : a (3/4) = π / 6 := by
  linarith [a4, compl (1/4) (3/4) (by norm_num) (by norm_num) (by norm_num)]

private lemma a49 : a (49/52) ≤ π / 6 := by
  rw [← a34]
  exact arccos_le_arccos (sqrt_le_sqrt (by norm_num : (3/4:ℝ) ≤ 49/52))

private lemma triSum : a (64/91) + a (25/52) = a (1/28) := by
  symm
  unfold a
  apply arccos_eq_of_eq_cos
  · exact add_nonneg (arccos_nonneg _) (arccos_nonneg _)
  · linarith [arccos_le_pi_div_two.mpr (sqrt_nonneg (64/91)), arccos_le_pi_div_two.mpr (sqrt_nonneg (25/52))]
  · rw [cos_add, cos_arccos (by linarith [sqrt_nonneg (64/91)]) ((sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩),
      cos_arccos (by linarith [sqrt_nonneg (25/52)]) ((sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩),
      sin_arccos, sin_arccos, sq_sqrt (by norm_num : (0:ℝ) ≤ 64/91), sq_sqrt (by norm_num : (0:ℝ) ≤ 25/52),
      ← sqrt_mul (by norm_num : (0:ℝ) ≤ 64/91), ← sqrt_mul (by norm_num : (0:ℝ) ≤ 1 - 64/91),
      show (64 / 91 : ℝ) * (25 / 52) = (40 / 13)^2 * (1 / 28) by norm_num,
      show (1 - 64 / 91 : ℝ) * (1 - 25 / 52) = (27 / 13)^2 * (1 / 28) by norm_num,
      sqrt_mul (sq_nonneg (40/13)), sqrt_mul (sq_nonneg (27/13)),
      sqrt_sq (by norm_num : (0:ℝ) ≤ 40/13), sqrt_sq (by norm_num : (0:ℝ) ≤ 27/13)]
    ring

private lemma angle_eval (u v : E3) :
    InnerProductGeometry.angle u v =
      let d := inner ℝ u v
      let b := (inner ℝ u u) * (inner ℝ v v)
      if 0 ≤ d then a (d^2 / b) else π - a (d^2 / b) := by
  dsimp only
  rw [InnerProductGeometry.angle, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  unfold a
  rw [sqrt_div (sq_nonneg _), sqrt_sq_eq_abs, ← mul_pow, sqrt_sq (by positivity)]
  split_ifs with h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg (lt_of_not_ge h), neg_div, arccos_neg]
    ring

private def inc (k : Fin 10) (s : Bool) : Finset (Fin 16 × Fin 3) :=
  ((Finset.univ : Finset (Fin 16)) ×ˢ (Finset.univ : Finset (Fin 3))).filter
    (fun ij => color ij.1 = s ∧ faces ij.1 ij.2 = k)

private def corner (ij : Fin 16 × Fin 3) : ℝ :=
  InnerProductGeometry.angle
    (tri ij.1 (ij.2+1) - tri ij.1 ij.2)
    (tri ij.1 (ij.2+2) - tri ij.1 ij.2)


private def v3 (x y z : ℝ) : E3 := !₂[x, y, z]

private lemma inner3 (x y z x' y' z' u v w : ℝ) :
    inner ℝ (v3 x y z - v3 u v w) (v3 x' y' z' - v3 u v w) =
      (x-u)*(x'-u)+(y-v)*(y'-v)+(z-w)*(z'-w) := by
  rw [PiLp.inner_apply, Fin.sum_univ_three, Real.inner_apply, Real.inner_apply, Real.inner_apply]
  rfl
set_option maxHeartbeats 800000

private lemma ang_0_0 : corner (0,0) = a (49/52) := by
  change InnerProductGeometry.angle (v3 12 0 12 - v3 0 0 0) (v3 12 3 9 - v3 0 0 0) = _
  rw [angle_eval]
  simp only [inner3]
  norm_num

private lemma ang_0_1 : corner (0,1) = a (1/4) := by
  change InnerProductGeometry.angle (v3 12 3 9 - v3 12 0 12) (v3 0 0 0 - v3 12 0 12) = _
  rw [angle_eval]
  simp only [inner3]
  norm_num

private lemma ang_0_2 : corner (0,2) = π - a (1/13) := by
  change InnerProductGeometry.angle (v3 0 0 0 - v3 12 3 9) (v3 12 0 12 - v3 12 3 9) = _
  rw [angle_eval]
  simp only [inner3]
  norm_num

private lemma ang_1_0 : corner (1,0) = a (3/4) := by
  change InnerProductGeometry.angle (v3 12 6 6 - v3 0 0 0) (v3 8 8 0 - v3 0 0 0) = _
  rw [angle_eval]
  simp only [inner3]
  norm_num

private lemma ang_1_1 : corner (1,1) = a (3/7) := by
  change InnerProductGeometry.angle (v3 8 8 0 - v3 12 6 6) (v3 0 0 0 - v3 12 6 6) = _
  rw [angle_eval]
  simp only [inner3]
  norm_num

private lemma ang_1_2 : corner (1,2) = π - a (1/28) := by
  change InnerProductGeometry.angle (v3 0 0 0 - v3 8 8 0) (v3 12 6 6 - v3 8 8 0) = _
  rw [angle_eval]
  simp only [inner3]
  norm_num

private lemma ang_2_0 : corner (2,0) = a (4/7) := by
  change InnerProductGeometry.angle (v3 8 8 0 - v3 12 6 6) (v3 12 9 3 - v3 12 6 6) = _
  rw [angle_eval]
  simp only [inner3]
  norm_num

private lemma ang_2_1 : corner (2,1) = a (64/91) := by
  change InnerProductGeometry.angle (v3 12 9 3 - v3 8 8 0) (v3 12 6 6 - v3 8 8 0) = _
  rw [angle_eval]
  simp only [inner3]
  norm_num

private lemma ang_2_2 : corner (2,2) = π - a (1/13) := by
  change InnerProductGeometry.angle (v3 12 6 6 - v3 12 9 3) (v3 8 8 0 - v3 12 9 3) = _
  rw [angle_eval]
  simp only [inner3]
  norm_num

private lemma ang_3_0 : corner (3,0) = a (12/13) := by
  change InnerProductGeometry.angle (v3 12 9 3 - v3 0 12 12) (v3 12 6 6 - v3 0 12 12) = _
  rw [angle_eval]
  simp only [inner3]
  norm_num

private lemma ang_3_1 : corner (3,1) = a (1/13) := by
  change InnerProductGeometry.angle (v3 12 6 6 - v3 12 9 3) (v3 0 12 12 - v3 12 9 3) = _
  rw [angle_eval]
  simp only [inner3]
  norm_num

private lemma ang_3_2 : corner (3,2) = a 0 := by
  change InnerProductGeometry.angle (v3 0 12 12 - v3 12 6 6) (v3 12 9 3 - v3 12 6 6) = _
  rw [angle_eval]
  simp only [inner3]
  norm_num

private lemma ang_4_0 : corner (4,0) = a (1/4) := by
  change InnerProductGeometry.angle (v3 12 3 9 - v3 12 0 12) (v3 8 4 12 - v3 12 0 12) = _
  rw [angle_eval]
  simp only [inner3]
  norm_num

private lemma ang_4_1 : corner (4,1) = a (1/13) := by
  change InnerProductGeometry.angle (v3 8 4 12 - v3 12 3 9) (v3 12 0 12 - v3 12 3 9) = _
  rw [angle_eval]
  simp only [inner3]
  norm_num

private lemma ang_4_2 : corner (4,2) = a (25/52) := by
  change InnerProductGeometry.angle (v3 12 0 12 - v3 8 4 12) (v3 12 3 9 - v3 8 4 12) = _
  rw [angle_eval]
  simp only [inner3]
  norm_num

private lemma ang_5_0 : corner (5,0) = a (1/4) := by
  change InnerProductGeometry.angle (v3 0 6 6 - v3 0 0 0) (v3 12 0 12 - v3 0 0 0) = _
  rw [angle_eval]
  simp only [inner3]
  norm_num

private lemma ang_5_1 : corner (5,1) = a 0 := by
  change InnerProductGeometry.angle (v3 12 0 12 - v3 0 6 6) (v3 0 0 0 - v3 0 6 6) = _
  rw [angle_eval]
  simp only [inner3]
  norm_num

private lemma ang_5_2 : corner (5,2) = a (3/4) := by
  change InnerProductGeometry.angle (v3 0 0 0 - v3 12 0 12) (v3 0 6 6 - v3 12 0 12) = _
  rw [angle_eval]
  simp only [inner3]
  norm_num

private lemma ang_6_0 : corner (6,0) = a (12/13) := by
  change InnerProductGeometry.angle (v3 8 4 12 - v3 0 6 6) (v3 12 0 12 - v3 0 6 6) = _
  rw [angle_eval]
  simp only [inner3]
  norm_num

private lemma ang_6_1 : corner (6,1) = π - a (25/52) := by
  change InnerProductGeometry.angle (v3 12 0 12 - v3 8 4 12) (v3 0 6 6 - v3 8 4 12) = _
  rw [angle_eval]
  simp only [inner3]
  norm_num

private lemma ang_6_2 : corner (6,2) = a (3/4) := by
  change InnerProductGeometry.angle (v3 0 6 6 - v3 12 0 12) (v3 8 4 12 - v3 12 0 12) = _
  rw [angle_eval]
  simp only [inner3]
  norm_num

private lemma ang_7_0 : corner (7,0) = a (1/4) := by
  change InnerProductGeometry.angle (v3 0 6 6 - v3 0 0 0) (v3 8 8 0 - v3 0 0 0) = _
  rw [angle_eval]
  simp only [inner3]
  norm_num

private lemma ang_7_1 : corner (7,1) = a (1/13) := by
  change InnerProductGeometry.angle (v3 8 8 0 - v3 0 6 6) (v3 0 0 0 - v3 0 6 6) = _
  rw [angle_eval]
  simp only [inner3]
  norm_num

private lemma ang_7_2 : corner (7,2) = a (25/52) := by
  change InnerProductGeometry.angle (v3 0 0 0 - v3 8 8 0) (v3 0 6 6 - v3 8 8 0) = _
  rw [angle_eval]
  simp only [inner3]
  norm_num

private lemma ang_8_0 : corner (8,0) = a (12/13) := by
  change InnerProductGeometry.angle (v3 12 3 9 - v3 0 0 0) (v3 12 6 6 - v3 0 0 0) = _
  rw [angle_eval]
  simp only [inner3]
  norm_num

private lemma ang_8_1 : corner (8,1) = a (1/13) := by
  change InnerProductGeometry.angle (v3 12 6 6 - v3 12 3 9) (v3 0 0 0 - v3 12 3 9) = _
  rw [angle_eval]
  simp only [inner3]
  norm_num

private lemma ang_8_2 : corner (8,2) = a 0 := by
  change InnerProductGeometry.angle (v3 0 0 0 - v3 12 6 6) (v3 12 3 9 - v3 12 6 6) = _
  rw [angle_eval]
  simp only [inner3]
  norm_num

private lemma ang_9_0 : corner (9,0) = a (1/4) := by
  change InnerProductGeometry.angle (v3 12 9 3 - v3 12 12 0) (v3 8 8 0 - v3 12 12 0) = _
  rw [angle_eval]
  simp only [inner3]
  norm_num

private lemma ang_9_1 : corner (9,1) = a (1/13) := by
  change InnerProductGeometry.angle (v3 8 8 0 - v3 12 9 3) (v3 12 12 0 - v3 12 9 3) = _
  rw [angle_eval]
  simp only [inner3]
  norm_num

private lemma ang_9_2 : corner (9,2) = a (25/52) := by
  change InnerProductGeometry.angle (v3 12 12 0 - v3 8 8 0) (v3 12 9 3 - v3 8 8 0) = _
  rw [angle_eval]
  simp only [inner3]
  norm_num

private lemma ang_10_0 : corner (10,0) = a (49/52) := by
  change InnerProductGeometry.angle (v3 12 12 0 - v3 0 12 12) (v3 12 9 3 - v3 0 12 12) = _
  rw [angle_eval]
  simp only [inner3]
  norm_num

private lemma ang_10_1 : corner (10,1) = a (1/4) := by
  change InnerProductGeometry.angle (v3 12 9 3 - v3 12 12 0) (v3 0 12 12 - v3 12 12 0) = _
  rw [angle_eval]
  simp only [inner3]
  norm_num

private lemma ang_10_2 : corner (10,2) = π - a (1/13) := by
  change InnerProductGeometry.angle (v3 0 12 12 - v3 12 9 3) (v3 12 12 0 - v3 12 9 3) = _
  rw [angle_eval]
  simp only [inner3]
  norm_num

private lemma ang_11_0 : corner (11,0) = a (3/4) := by
  change InnerProductGeometry.angle (v3 12 6 6 - v3 0 12 12) (v3 8 4 12 - v3 0 12 12) = _
  rw [angle_eval]
  simp only [inner3]
  norm_num

private lemma ang_11_1 : corner (11,1) = a (3/7) := by
  change InnerProductGeometry.angle (v3 8 4 12 - v3 12 6 6) (v3 0 12 12 - v3 12 6 6) = _
  rw [angle_eval]
  simp only [inner3]
  norm_num

private lemma ang_11_2 : corner (11,2) = π - a (1/28) := by
  change InnerProductGeometry.angle (v3 0 12 12 - v3 8 4 12) (v3 12 6 6 - v3 8 4 12) = _
  rw [angle_eval]
  simp only [inner3]
  norm_num

private lemma ang_12_0 : corner (12,0) = a (64/91) := by
  change InnerProductGeometry.angle (v3 12 6 6 - v3 8 4 12) (v3 12 3 9 - v3 8 4 12) = _
  rw [angle_eval]
  simp only [inner3]
  norm_num

private lemma ang_12_1 : corner (12,1) = a (4/7) := by
  change InnerProductGeometry.angle (v3 12 3 9 - v3 12 6 6) (v3 8 4 12 - v3 12 6 6) = _
  rw [angle_eval]
  simp only [inner3]
  norm_num

private lemma ang_12_2 : corner (12,2) = π - a (1/13) := by
  change InnerProductGeometry.angle (v3 8 4 12 - v3 12 3 9) (v3 12 6 6 - v3 12 3 9) = _
  rw [angle_eval]
  simp only [inner3]
  norm_num

private lemma ang_13_0 : corner (13,0) = a (1/13) := by
  change InnerProductGeometry.angle (v3 0 12 12 - v3 0 6 6) (v3 8 4 12 - v3 0 6 6) = _
  rw [angle_eval]
  simp only [inner3]
  norm_num

private lemma ang_13_1 : corner (13,1) = a (1/4) := by
  change InnerProductGeometry.angle (v3 8 4 12 - v3 0 12 12) (v3 0 6 6 - v3 0 12 12) = _
  rw [angle_eval]
  simp only [inner3]
  norm_num

private lemma ang_13_2 : corner (13,2) = a (25/52) := by
  change InnerProductGeometry.angle (v3 0 6 6 - v3 8 4 12) (v3 0 12 12 - v3 8 4 12) = _
  rw [angle_eval]
  simp only [inner3]
  norm_num

private lemma ang_14_0 : corner (14,0) = a (1/4) := by
  change InnerProductGeometry.angle (v3 0 6 6 - v3 0 12 12) (v3 12 12 0 - v3 0 12 12) = _
  rw [angle_eval]
  simp only [inner3]
  norm_num

private lemma ang_14_1 : corner (14,1) = a 0 := by
  change InnerProductGeometry.angle (v3 12 12 0 - v3 0 6 6) (v3 0 12 12 - v3 0 6 6) = _
  rw [angle_eval]
  simp only [inner3]
  norm_num

private lemma ang_14_2 : corner (14,2) = a (3/4) := by
  change InnerProductGeometry.angle (v3 0 12 12 - v3 12 12 0) (v3 0 6 6 - v3 12 12 0) = _
  rw [angle_eval]
  simp only [inner3]
  norm_num

private lemma ang_15_0 : corner (15,0) = a (12/13) := by
  change InnerProductGeometry.angle (v3 8 8 0 - v3 0 6 6) (v3 12 12 0 - v3 0 6 6) = _
  rw [angle_eval]
  simp only [inner3]
  norm_num

private lemma ang_15_1 : corner (15,1) = π - a (25/52) := by
  change InnerProductGeometry.angle (v3 12 12 0 - v3 8 8 0) (v3 0 6 6 - v3 8 8 0) = _
  rw [angle_eval]
  simp only [inner3]
  norm_num

private lemma ang_15_2 : corner (15,2) = a (3/4) := by
  change InnerProductGeometry.angle (v3 0 6 6 - v3 12 12 0) (v3 8 8 0 - v3 12 12 0) = _
  rw [angle_eval]
  simp only [inner3]
  norm_num

private lemma at_0_false : ∑ ij ∈ inc 0 false, corner ij ≤ π := by
  have hv : inc 0 false = {(8,0)} := by decide
  rw [hv]
  rw [Finset.sum_singleton, ang_8_0]
  exact arccos_le_pi _

private lemma at_0_true : ∑ ij ∈ inc 0 true, corner ij ≤ π := by
  have hv : inc 0 true = {(0,0), (1,0), (5,0), (7,0)} := by decide
  rw [hv]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    ang_0_0, ang_1_0, ang_5_0, ang_7_0]
  linarith [a49, a34, a4]

private lemma at_1_false : ∑ ij ∈ inc 1 false, corner ij ≤ π := by
  have hv : inc 1 false = {(10,0), (11,0), (13,1), (14,0)} := by decide
  rw [hv]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    ang_10_0, ang_11_0, ang_13_1, ang_14_0]
  linarith [a49, a34, a4]

private lemma at_1_true : ∑ ij ∈ inc 1 true, corner ij ≤ π := by
  have hv : inc 1 true = {(3,0)} := by decide
  rw [hv]
  rw [Finset.sum_singleton, ang_3_0]
  exact arccos_le_pi _

private lemma at_2_false : ∑ ij ∈ inc 2 false, corner ij ≤ π := by
  have hv : inc 2 false = ∅ := by decide
  rw [hv]
  exact (show (∑ ij ∈ (∅ : Finset (Fin 16 × Fin 3)), corner ij) ≤ π from by simpa using pi_pos.le)

private lemma at_2_true : ∑ ij ∈ inc 2 true, corner ij ≤ π := by
  have hv : inc 2 true = {(0,1), (4,0), (5,2), (6,2)} := by decide
  rw [hv]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    ang_0_1, ang_4_0, ang_5_2, ang_6_2]
  linarith [a4, a34]

private lemma at_3_false : ∑ ij ∈ inc 3 false, corner ij ≤ π := by
  have hv : inc 3 false = {(9,0), (10,1), (14,2), (15,2)} := by decide
  rw [hv]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    ang_9_0, ang_10_1, ang_14_2, ang_15_2]
  linarith [a4, a34]

private lemma at_3_true : ∑ ij ∈ inc 3 true, corner ij ≤ π := by
  have hv : inc 3 true = ∅ := by decide
  rw [hv]
  exact (show (∑ ij ∈ (∅ : Finset (Fin 16 × Fin 3)), corner ij) ≤ π from by simpa using pi_pos.le)

private lemma at_4_false : ∑ ij ∈ inc 4 false, corner ij ≤ π := by
  have hv : inc 4 false = {(8,1), (12,2)} := by decide
  rw [hv]
  rw [Finset.sum_insert (by decide), Finset.sum_singleton,
    ang_8_1, ang_12_2]
  linarith

private lemma at_4_true : ∑ ij ∈ inc 4 true, corner ij ≤ π := by
  have hv : inc 4 true = {(0,2), (4,1)} := by decide
  rw [hv]
  rw [Finset.sum_insert (by decide), Finset.sum_singleton,
    ang_0_2, ang_4_1]
  linarith

private lemma at_5_false : ∑ ij ∈ inc 5 false, corner ij ≤ π := by
  have hv : inc 5 false = {(8,2), (11,1), (12,1)} := by decide
  rw [hv]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    ang_8_2, ang_11_1, ang_12_1]
  linarith [a0, compl (3/7) (4/7) (by norm_num) (by norm_num) (by norm_num)]

private lemma at_5_true : ∑ ij ∈ inc 5 true, corner ij ≤ π := by
  have hv : inc 5 true = {(1,1), (2,0), (3,2)} := by decide
  rw [hv]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    ang_1_1, ang_2_0, ang_3_2]
  linarith [a0, compl (3/7) (4/7) (by norm_num) (by norm_num) (by norm_num)]

private lemma at_6_false : ∑ ij ∈ inc 6 false, corner ij ≤ π := by
  have hv : inc 6 false = {(9,1), (10,2)} := by decide
  rw [hv]
  rw [Finset.sum_insert (by decide), Finset.sum_singleton,
    ang_9_1, ang_10_2]
  linarith

private lemma at_6_true : ∑ ij ∈ inc 6 true, corner ij ≤ π := by
  have hv : inc 6 true = {(2,2), (3,1)} := by decide
  rw [hv]
  rw [Finset.sum_insert (by decide), Finset.sum_singleton,
    ang_2_2, ang_3_1]
  linarith

private lemma at_7_false : ∑ ij ∈ inc 7 false, corner ij ≤ π := by
  have hv : inc 7 false = {(13,0), (14,1), (15,0)} := by decide
  rw [hv]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    ang_13_0, ang_14_1, ang_15_0]
  linarith [a0, compl (12/13) (1/13) (by norm_num) (by norm_num) (by norm_num)]

private lemma at_7_true : ∑ ij ∈ inc 7 true, corner ij ≤ π := by
  have hv : inc 7 true = {(5,1), (6,0), (7,1)} := by decide
  rw [hv]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    ang_5_1, ang_6_0, ang_7_1]
  linarith [a0, compl (12/13) (1/13) (by norm_num) (by norm_num) (by norm_num)]

private lemma at_8_false : ∑ ij ∈ inc 8 false, corner ij ≤ π := by
  have hv : inc 8 false = {(11,2), (12,0), (13,2)} := by decide
  rw [hv]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    ang_11_2, ang_12_0, ang_13_2]
  linarith [triSum]

private lemma at_8_true : ∑ ij ∈ inc 8 true, corner ij ≤ π := by
  have hv : inc 8 true = {(4,2), (6,1)} := by decide
  rw [hv]
  rw [Finset.sum_insert (by decide), Finset.sum_singleton,
    ang_4_2, ang_6_1]
  linarith

private lemma at_9_false : ∑ ij ∈ inc 9 false, corner ij ≤ π := by
  have hv : inc 9 false = {(9,2), (15,1)} := by decide
  rw [hv]
  rw [Finset.sum_insert (by decide), Finset.sum_singleton,
    ang_9_2, ang_15_1]
  linarith

private lemma at_9_true : ∑ ij ∈ inc 9 true, corner ij ≤ π := by
  have hv : inc 9 true = {(1,2), (2,1), (7,2)} := by decide
  rw [hv]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    ang_1_2, ang_2_1, ang_7_2]
  linarith [triSum]

private theorem bound (k : Fin 10) (s : Bool) : ∑ ij ∈ inc k s, corner ij ≤ π := by
  fin_cases k <;> cases s
  · exact at_0_false
  · exact at_0_true
  · exact at_1_false
  · exact at_1_true
  · exact at_2_false
  · exact at_2_true
  · exact at_3_false
  · exact at_3_true
  · exact at_4_false
  · exact at_4_true
  · exact at_5_false
  · exact at_5_true
  · exact at_6_false
  · exact at_6_true
  · exact at_7_false
  · exact at_7_true
  · exact at_8_false
  · exact at_8_true
  · exact at_9_false
  · exact at_9_true

end AngleCheck

theorem angle_bound (hinj : Function.Injective pt) :
    ∀ x ∈ curve, ∀ s : Bool,
      (∑ i : Fin 16, ∑ j : Fin 3,
        if color i = s ∧ tri i j = x then
          InnerProductGeometry.angle (tri i (j+1) - x) (tri i (j+2) - x) else 0) ≤ Real.pi := by
  classical
  intro x _ s
  by_cases h : ∃ k : Fin 10, pt k = x
  · obtain ⟨k, rfl⟩ := h
    refine le_trans (le_of_eq ?_) (AngleCheck.bound k s)
    rw [AngleCheck.inc, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [AngleCheck.corner, tri, hinj.eq_iff]
    by_cases e : faces i j = k <;> simp [e]
  · push Not at h
    simp [tri, h, Real.pi_pos.le]

end
end

theorem solution : ¬ (
    let Q := fun (v : Fin 4 → EuclideanSpace ℝ (Fin 3)) (C : Set (EuclideanSpace ℝ (Fin 3))) =>
      Nonempty (C ≃ₜ Metric.sphere (0 : ℂ) 1) ∧
      ∃ m : ℕ, ∃ t : Fin m → Fin 3 → EuclideanSpace ℝ (Fin 3), ∃ side : Fin m → Bool,
        let V := fun i => Set.range (t i)
        let T := fun i => convexHull ℝ (V i)
        (∀ i, AffineIndependent ℝ (t i)) ∧
        (⋃ i, T i) = frontier (convexHull ℝ (Set.range v)) ∧
        (∀ i j, i ≠ j → V i ≠ V j ∧ T i ∩ T j = convexHull ℝ (V i ∩ V j)) ∧
        C = {x | ∃ i j, side i ≠ side j ∧ x ∈ T i ∩ T j} ∧
        ∀ x ∈ C, ∀ s : Bool,
          (∑ i : Fin m, ∑ j : Fin 3,
            if side i = s ∧ t i j = x then
              InnerProductGeometry.angle (t i (j+1) - x) (t i (j+2) - x) else 0) ≤ Real.pi
    ∀ v, AffineIndependent ℝ v → ∀ C, Q v C →
      ∀ i j, i ≠ j → Set.range v ∩ C = {v i, v j} → segment ℝ (v i) (v j) ⊆ C) := by
  intro h
  have simple : Nonempty (curve ≃ₜ Metric.sphere (0 : ℂ) 1) :=
    polygonCircle loopPt Mesh.loop_inj Mesh.sInt
  apply Mesh.missed
  exact h tet Mesh.tet_ind curve
    ⟨simple, 16, tri, color, Mesh.tri_ind, tet_cover Mesh.tet_ind, Mesh.complex_ok Mesh.pt_inj, Mesh.boundary,
      angle_bound Mesh.pt_inj⟩ 0 1 (by decide) Mesh.vertices
