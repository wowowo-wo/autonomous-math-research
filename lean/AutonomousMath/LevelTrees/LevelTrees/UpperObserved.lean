import LevelTrees.UpperLabels
import LevelTrees.UpperMST
import LevelTrees.ClosureUnique

/-! # Recovery from edge weight multisets alone -/

namespace LevelTrees.Upper
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {d d' : Table V} {r : V → ℝ}
  {A : Finset V} {B T : Edges V} {p : ℕ} {data : ℕ → Multiset ℝ}

/-- A minimum-cost spanning set can be pruned to a tree. -/
theorem mst_tree (hd : Metric d) (A : Finset V) : ∃ T, IsTree T A ∧ length d T = mst d A := by
  obtain ⟨E,h,e⟩ := (mst_best d A).1
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    by_cases red : ∃ a ∈ E, Joined (E.erase a) a.1 a.2
    · obtain ⟨a,ha,alt⟩ := red
      have t := h.erase_of_redundant alt
      exact ih _ (erase_ssubset ha) t
        (le_antisymm ((length_mono hd (erase_subset _ _)).trans_eq e) ((mst_best _ _).2 _ t))
    refine ⟨E,⟨h,?_⟩,e⟩
    intro a ha
    let c (x) := decide (Joined (E.erase a) a.1 x)
    have sep : c a.1 ≠ c a.2 := fun eq =>
      red ⟨a,ha,(decide_eq_decide.mp eq).mp (Joined.refl _ _)⟩
    refine ⟨c,sep,fun g hg diff => ?_⟩
    by_contra ne
    exact diff (decide_eq_decide.mpr
      ((Joined.edge (mem_erase.mpr ⟨Ne.symm ne,hg⟩)).reach_iff _))

def weights (d : Table V) (T : Edges V) := T.val.map fun e => d e.1 e.2

def clipped (b : ℝ) (w : Multiset ℝ) := (w.map fun z => min z b).sum

omit [Fintype V] in
theorem clipped_eq (d : Table V) (T : Edges V) (b : ℝ) :
    clipped b (weights d T) = length (cap d b) T := by
  unfold clipped weights
  rw [Multiset.map_map]
  rfl

/-- Only p levels are used, and when all labels are zero no data are needed. -/
def Reports (d : Table V) (r : V → ℝ) (p : ℕ) (data : ℕ → Multiset ℝ) : Prop :=
  0 < highest r → ∀ i < p, ∃ T, Span T (level r (band (highest r) p (i+1))) ∧
    length d T = mst d (level r (band (highest r) p (i+1))) ∧ weights d T = data i

def readout (D : ℝ) (p : ℕ) (data : ℕ → Multiset ℝ) :=
  if D = 0 then 0 else
    D + ∑ i ∈ range p, (band D p i + clipped (band D p i) (data i))

theorem reports_exist (hd : Metric d) (r : V → ℝ) (p : ℕ) :
    ∃ data, Reports d r p data := by
  choose T tree eq using fun i => mst_tree hd (level r (band (highest r) p (i+1)))
  exact ⟨fun i => weights d (T i), fun _ i _ => ⟨T i,(tree i).toSpan,eq i,rfl⟩⟩

theorem Reports.read (hd : Metric d) (rep : Reports d r p data) :
    readout (highest r) p data = estimate d r (highest r) p := by
  unfold readout
  rcases (highest_nn r).eq_or_lt with z|pos
  · rw [ite_eq_left z.symm,← z,estimate_zero hd]
  rw [ite_eq_right pos.ne',estimate]
  refine congrArg (_ + ·) (sum_congr rfl fun i hi => ?_)
  obtain ⟨T,h,eq,e⟩ := rep pos i (mem_range.mp hi)
  rw [← e,clipped_eq,h.cap_mst hd (band_nn (highest_nn r) _ _) eq]

/-- Identical named weighted trees at all positive thresholds in particular
supply a common list of weight multisets on the chosen levels. -/
theorem common_reports (hp : 2 ≤ p)
    (h : ∀ t, 0 < t → (level r t).Nonempty → ∃ T, Span T (level r t) ∧
      length d T = mst d (level r t) ∧ length d' T = mst d' (level r t) ∧
      ∀ e ∈ T, d e.1 e.2 = d' e.1 e.2) :
    ∃ data, Reports d r p data ∧ Reports d' r p data := by
  by_cases pos : 0 < highest r
  · obtain ⟨x,hx⟩ := attain pos
    have mem (i) : (level r (band (highest r) p (i+1))).Nonempty :=
      ⟨x,mem_filter.mpr ⟨mem_univ _,(band_le pos.le hp _).trans_eq hx.symm⟩⟩
    have pb (i : ℕ) : 0 < band (highest r) p (i+1) := by
      have hp' : 0 < p := by omega
      unfold band
      positivity
    choose T sp eq eq' same using fun i => h _ (pb i) (mem i)
    refine ⟨fun i => weights d (T i),fun _ i _ => ⟨_,sp i,eq i,rfl⟩,
      fun _ i _ => ⟨_,sp i,eq' i,?_⟩⟩
    exact Multiset.map_congr rfl fun e he => (same i e he).symm
  exact ⟨fun _ => 0,fun q => (pos q).elim,fun q => (pos q).elim⟩

variable [DecidableEq V]

theorem potential_uncertainty (hd : Metric d) (hd' : Metric d') (hp : 2 ≤ p)
    (hr : ∀ x, 0 ≤ r x) (size : (positive r).card ≤ p^p)
    (rep : Reports d r p data) (rep' : Reports d' r p data) :
    potential d r ≤ (2*(p:ℝ)+1) * potential d' r := by
  have eq := (rep.read hd).symm.trans (rep'.read hd')
  exact ((bounds hd hp hr size).1.trans_eq eq).trans (bounds hd' hp hr size).2

theorem demand_uncertainty (hd : Metric d) (hd' : Metric d') (hp : 2 ≤ p)
    (lab : Labels d B r) (lab' : Labels d' B r) (size : (positive r).card ≤ p^p)
    (rep : Reports d r p data) (rep' : Reports d' r p data) :
    opt d B ≤ (2*(p:ℝ)+3) * opt d' B := by
  have eq := (rep.read hd).symm.trans (rep'.read hd')
  exact ((demand_bounds hd hp lab size).1.trans_eq eq).trans (demand_bounds hd' hp lab' size).2

end
end LevelTrees.Upper
