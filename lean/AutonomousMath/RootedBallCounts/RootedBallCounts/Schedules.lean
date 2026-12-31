import RootedBallCounts.UpperOwners
import RootedBallCounts.UpperPartition
import RootedBallCounts.Boundaries
import Mathlib.Data.Finset.Sort

namespace RootedBallCounts
open Finset Carving
namespace Distances
noncomputable section
open scoped Classical

variable {V : Type} {G : Distances V} {s : ℕ} {R : Finset ℕ}

/-- The constant for unit-ball overlap at the sparse centers. -/
def overlapCap : ℕ := starBound 600001 (600001*3+1)

def radii (R : Finset ℕ) (j : ℕ) :=
  if h : j < R.card then (R.orderEmbOfFin rfl) ⟨j,h⟩ else 0

theorem radii_mem {j : ℕ} (hj : j < R.card) : radii R j ∈ R := by
  simp only [radii,dite_eq_left hj]
  exact orderEmbOfFin_mem _ _ _

theorem radii_inc (R : Finset ℕ) (j : ℕ) (hj : j+1 < R.card) :
    radii R j < radii R (j+1) := by
  simp only [radii,dite_eq_left hj,dite_eq_left (show j < R.card by omega)]
  exact (R.orderEmbOfFin rfl).strictMono (show (⟨j,by omega⟩ : Fin R.card) < ⟨j+1,hj⟩ from
    Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))

theorem cut_mem {h : ℕ} {L : List (Schedule V h)} {J : List ℕ} {U : Set V}
    (hu : U ∈ cuts L J) : ∃ a ∈ L, ∃ j ∈ J, U = a.hood j := by
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hu
  unfold cuts at *
  rw [List.getElem_zipWith]
  exact ⟨_,List.getElem_mem _,_,List.getElem_mem _,rfl⟩

theorem cut_from {h : ℕ} {L : List (Schedule V h)} {J : List ℕ} {a : Schedule V h}
    (len : J.length = L.length) (ha : a ∈ L) : ∃ j ∈ J, a.hood j ∈ cuts L J := by
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem ha
  have lt : i < J.length := len.symm ▸ hi
  exact ⟨J[i],List.getElem_mem _,List.mem_iff_getElem.mpr
    ⟨i,by simp [cuts,len,hi],by simp [cuts]⟩⟩

variable [Fintype V]

def unit (G : Distances V) (x : V) := univ.filter fun y => G.d x y ≤ 1

@[simp] theorem mem_unit (x y : V) : y ∈ G.unit x ↔ G.d x y ≤ 1 := by simp [unit]

def sparseSchedule (G : Distances V) (s : ℕ) (p : V) : Schedule V (s+1) :=
  ⟨G.d p, fun j => s+j, fun _ _ => by omega⟩

theorem sparse_overlap (B : Finset V) (x : V) :
    overlap (↑(G.unit x)) (B.toList.map (G.sparseSchedule s)) ≤
      ((B.filter (fun p => G.d p x ≤ 2*s+1)).card : ℝ) := by
  unfold overlap
  rw [List.map_map, ← List.sum_toFinset _ B.nodup_toList, toList_toFinset, ← sum_boole]
  apply sum_le_sum
  intro p _
  simp only [Function.comp_apply,near]
  split
  · next h =>
    obtain ⟨j,hj,y,hy,hmem⟩ := h
    have xy := (mem_unit x y).mp hy
    change G.d p y ≤ s+j at hmem
    have h := G.tri p y x
    rw [G.symm y x] at h
    rw [ite_eq_left (show G.d p x ≤ 2*s+1 by omega)]
  · split <;> simp

def medianSchedule {p : V} (m : G.Hub s p) (h : s ≤ R.card) : Schedule V s :=
  ⟨m.dist, radii R, fun i hi => radii_inc R i (lt_of_lt_of_le hi h)⟩

theorem crossing_value {p x : V} (m : G.Hub s p) (h : s ≤ R.card) (j : ℕ)
    (cut : splitAtBall (↑(G.unit x)) ((medianSchedule m h).hood j)) :
    m.dist x = radii R j ∨ m.dist x = radii R j + 1 := by
  obtain ⟨⟨y,hy,ey⟩,hn⟩ := cut
  obtain ⟨z,hz,ez⟩ := Set.not_subset.mp hn
  change m.dist y ≤ radii R j at ey
  change ¬ m.dist z ≤ radii R j at ez
  have xy := (mem_unit x y).mp hy
  have xz := (mem_unit x z).mp hz
  have a := m.lip x y
  have b := m.lip z x
  rw [G.symm z x] at b
  omega

/-- Geometric conditions needed by the first-hit bound, with no degree
hypothesis. The order of chart roots is fixed before admissible radii are
chosen, so the radii can depend on the list of charts. -/
structure Plan (G : Distances V) (s : ℕ) where
  a : List V
  b : List V
  eligible : ∀ p ∈ a, G.Eligible s p
  lenA : a.length ≤ budget (Fintype.card V) s
  lenB : b.length ≤ budget (Fintype.card V) s
  cover : ∀ x, (∃ p ∈ a, G.d p x ≤ 150*s) ∨ (∃ p ∈ b, G.d p x ≤ s)
  cap : ∀ x, overlap (↑(G.unit x)) (b.map (G.sparseSchedule s)) ≤ (overlapCap : ℝ)

theorem plan (geo : G.Geodesic) (hs : 10^7 ≤ s) : Nonempty (G.Plan s) := by
  obtain ⟨A,B,ha,hb,elig,cov,cap⟩ := G.centers geo s hs
  refine ⟨⟨A.toList,B.toList,?_,by simpa using ha,by simpa using hb,?_,?_⟩⟩
  · simpa using elig
  · simpa using cov
  · intro x
    exact (sparse_overlap B x).trans (Nat.cast_le.mpr (cap x))

namespace Plan

variable (P : G.Plan s)

def med (p : {v // v ∈ P.a}) := Classical.choice (P.eligible p.val p.property).hub

def early (h : s ≤ R.card) := P.a.attach.map (fun p => medianSchedule (P.med p) h)

def late := P.b.map (G.sparseSchedule s)

theorem osc_early (h : s ≤ R.card) :
    ∀ a ∈ P.early h, ∀ x, ∀ y ∈ G.unit x, ∀ z ∈ G.unit x, a.d z ≤ a.d y + 2 := by
  intro a ha x y hy z hz
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp ha
  have l := (P.med p).lip z y
  have t := G.tri z x y
  rw [G.symm z x] at t
  rw [mem_unit] at hy hz
  change (P.med p).dist z ≤ (P.med p).dist y + 2
  omega

theorem osc_late :
    ∀ a ∈ P.late, ∀ x, ∀ y ∈ G.unit x, ∀ z ∈ G.unit x, a.d z ≤ a.d y + 2 := by
  intro a ha x y hy z hz
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp ha
  have t := G.tri p y z
  have u := G.tri y x z
  rw [G.symm y x] at u
  rw [mem_unit] at hy hz
  change G.d p z ≤ G.d p y + 2
  omega

variable {is js : List ℕ}

theorem covered (h : s ≤ R.card) (rng : R ⊆ Icc (150*s) (300*s))
    (le : is.length = (P.early h).length) (ll : js.length = P.late.length)
    (valid : ∀ i ∈ is, i < s) (x : V) :
    ∃ U ∈ cuts (P.early h) is ++ cuts P.late js, x ∈ U := by
  rcases P.cover x with ⟨p,hp,d⟩ | ⟨p,hp,d⟩
  · let u : {v // v ∈ P.a} := ⟨p,hp⟩
    obtain ⟨j,hj,m⟩ := cut_from le (a := medianSchedule (P.med u) h)
      (List.mem_map.mpr ⟨u,List.mem_attach _ _,rfl⟩)
    have lo := (mem_Icc.mp (rng (radii_mem (lt_of_lt_of_le (valid j hj) h)))).1
    rw [G.symm p x] at d
    exact ⟨_,List.mem_append_left _ m, ((P.med u).le_root x).trans (d.trans lo)⟩
  · obtain ⟨j,_,m⟩ := cut_from ll (a := G.sparseSchedule s p)
      (List.mem_map.mpr ⟨p,hp,rfl⟩)
    exact ⟨_,List.mem_append_right _ m,d.trans (Nat.le_add_right _ _)⟩

theorem short (h : s ≤ R.card) {x : V}
    (split : ∃ U ∈ cuts (P.early h) is, splitAtBall (↑(G.unit x)) U) :
    ∃ p, ∃ m : G.Hub s p, ∃ j ∈ is,
      m.dist x = radii R j ∨ m.dist x = radii R j+1 := by
  obtain ⟨U,hU,hu⟩ := split
  obtain ⟨a,ha,j,hj,rfl⟩ := cut_mem hU
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp ha
  exact ⟨_,P.med p,j,hj,crossing_value _ h j hu⟩

theorem close (h : s ≤ R.card) (rng : R ⊆ Icc (150*s) (300*s))
    (le : is.length = (P.early h).length) (ll : js.length = P.late.length)
    (valid : ∀ i ∈ is, i < s) (valid' : ∀ j ∈ js, j < s+1) (x : V) :
    ∃ p, (P.a ++ P.b)[owner (cuts (P.early h) is ++ cuts P.late js) x]? = some p ∧
      G.d p x ≤ 380*s := by
  obtain ⟨U,hu,hx⟩ := owner_mem (P.covered h rng le ll valid x)
  generalize owner _ x = i at hu ⊢
  have len : (cuts (P.early h) is).length = P.a.length := by simp [cuts,le,early]
  by_cases lt : i < P.a.length
  · rw [List.getElem?_append_left (by omega)] at hu
    rw [List.getElem?_append_left lt,List.getElem?_eq_getElem lt]
    refine ⟨_,rfl,?_⟩
    have hi : i < (cuts (P.early h) is).length := by omega
    rw [List.getElem?_eq_getElem hi] at hu
    have hu' := Option.some.inj hu
    subst U
    simp only [cuts,early,List.getElem_zipWith,List.getElem_map,Schedule.hood,
      Set.mem_ofPred_eq,medianSchedule] at hx
    have j : i < is.length := by simp [le,early,lt]
    have hi' := (mem_Icc.mp (rng (radii_mem (lt_of_lt_of_le
      (valid is[i] (List.getElem_mem _)) h)))).2
    have up := (P.med (P.a.attach[i]'(by simpa using lt))).root_le x
    simp only [List.getElem_attach] at up hx
    omega
  · rw [List.getElem?_append_right (by omega),len] at hu
    rw [List.getElem?_append_right (by omega)]
    obtain ⟨hi,eq⟩ := List.getElem?_eq_some_iff.mp hu
    have j : i - P.a.length < P.b.length := by simpa [cuts,ll,late] using hi
    rw [List.getElem?_eq_getElem j]
    refine ⟨_,rfl,?_⟩
    subst U
    simp only [cuts,late,List.getElem_zipWith,List.getElem_map,Schedule.hood,
      Set.mem_ofPred_eq,sparseSchedule] at hx
    have k : i - P.a.length < js.length := by simpa [ll,late] using j
    have := valid' js[i-P.a.length] (List.getElem_mem _)
    omega

end Plan
end
end Distances
end RootedBallCounts
