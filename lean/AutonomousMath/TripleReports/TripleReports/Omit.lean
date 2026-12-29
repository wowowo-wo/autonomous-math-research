import TripleReports.OmitPair
import Mathlib.Analysis.Real.Sqrt

/-! # Necessary observations for nonadaptive recovery

If the queried triples omit `xyz`, two metrics can produce exactly the
same answers on the queried rows. Even the estimate of the single
distance `xy` then requires the full-metric factor.
-/

namespace TripleReports.Omit

variable {V : Type} {x y z : V} {A B Q K L : ℝ} {d e : ArrayOn V}

/-- Equality of answers on a fixed family of unordered triples. -/
def SameOn (s : Set (Set V)) (T U : Report V) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ({i,j,k} : Set V) ∈ s → T i j k = U i j k

/-- The estimator can use only the answers on the specified family. -/
def UsesOnly (s : Set (Set V)) (D : Report V → ArrayOn V) : Prop :=
  ∀ T U, SameOn s T U → D T = D U

variable {s : Set (Set V)}

/-- Complete the observed rows to two noisy reports. On the omitted
triple use the original row of the corresponding metric. -/
theorem common (ha : 1 ≤ A) (hb : 1 ≤ B) (hd : IsMetric d) (he : IsMetric e)
    (miss : ({x,y,z} : Set V) ∉ s) (h : AgreeExcept x y z (A*B) d e) :
    ∃ T U, ReportsNear A (table d) T ∧ ReportsNear B (table e) U ∧ SameOn s T U := by
  classical
  let row : Report V := fun i j k =>
    (min (A*(table d i j k).1) (B*(table e i j k).1),
     min (A*(table d i j k).2) (B*(table e i j k).2))
  let fill (f : ArrayOn V) : Report V := fun i j k =>
    if ({i,j,k} : Set V) = {x,y,z} then table f i j k else row i j k
  have diag {a r : ℝ} (p : 0 < a) (hr : 1 ≤ r) : Near r a a :=
    ⟨le_mul_of_one_le_left p.le hr,le_mul_of_one_le_left p.le hr⟩
  have both (i j k : V) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
      (Near A (table d i j k).1 (fill d i j k).1 ∧
       Near A (table d i j k).2 (fill d i j k).2) ∧
      (Near B (table e i j k).1 (fill e i j k).1 ∧
       Near B (table e i j k).2 (fill e i j k).2) := by
    have p := table_pos hd ij ik jk
    have q := table_pos he ij ik jk
    unfold fill
    split
    · exact ⟨⟨diag p.1 ha,diag p.2 ha⟩,diag q.1 hb,diag q.2 hb⟩
    next ne =>
      obtain ⟨lo,mid⟩ := h i j k ij ik jk ne
      have a := intermediate ha hb p.1 q.1 lo
      have b := intermediate ha hb p.2 q.2 mid
      exact ⟨⟨a.1,b.1⟩,a.2,b.2⟩
  refine ⟨fill d,fill e,fun i j k ij ik jk => (both i j k ij ik jk).1,
    fun i j k ij ik jk => (both i j k ij ik jk).2,?_⟩
  intro i j k _ _ _ member
  have ne : ({i,j,k} : Set V) ≠ {x,y,z} := fun eq => miss (eq ▸ member)
  simp only [fill,ite_eq_right ne]

variable [Fintype V] {D : Report V → ArrayOn V}

/-- Accuracy of a clipped-distance estimate at a prescribed noise level.
The lower bound does not require the output to satisfy the metric axioms. -/
def Accurate (D : Report V → ArrayOn V) (Q K : ℝ) : Prop :=
  ∀ (T : Report V) (d : ArrayOn V), IsMetric d → ReportsNear Q (table d) T →
    ∀ i j, Near K (clip d i j) (D T i j)

/-- Omitting one triple forces the full two-radius inequality. -/
theorem product_lower (hn : 5 ≤ Fintype.card V) (ha : 1 ≤ A) (hb : 1 ≤ B)
    (hk : 1 ≤ K) (hl : 1 ≤ L) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (miss : ({x,y,z} : Set V) ∉ s) (use : UsesOnly s D)
    (a : Accurate D A K) (b : Accurate D B L) : fullFactor (A*B) ≤ K*L := by
  obtain ⟨d,e,hd,he,cd,ce,ratio,agree⟩ :=
    extremizers hn (one_le_mul_of_one_le_of_one_le ha hb) xy xz yz
  obtain ⟨T,U,td,ue,same⟩ := common ha hb hd he miss agree
  have u := a T d hd td x y
  have v := b U e he ue x y
  rw [cd,use T U same] at u
  rw [ce] at v
  have h := u.trans v.symm (zero_le_one.trans hk) (zero_le_one.trans hl)
  exact le_of_mul_le_mul_right (ratio.ge.trans h.1) (he.pos x y xy)

/-- Any fixed family missing a triple has worst-case factor at least
`√(Q⁶+Q²)` at noise factor `Q`. -/
theorem lower (hn : 5 ≤ Fintype.card V) (hq : 1 ≤ Q) (hk : 1 ≤ K)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (miss : ({x,y,z} : Set V) ∉ s)
    (use : UsesOnly s D) (acc : Accurate D Q K) : Real.sqrt (Q^6 + Q^2) ≤ K := by
  have h := product_lower hn hq hq hk hk xy xz yz miss use acc acc
  unfold fullFactor at h
  rw [← sq Q,← pow_mul,← sq K] at h
  exact Real.sqrt_le_iff.mpr ⟨zero_le_one.trans hk,h⟩

/-- Below the transition the optimal clipped factor is `Q^5`.
Attaining it requires observing every triple. -/
theorem every_triple (hn : 5 ≤ Fintype.card V) (hq : 1 ≤ Q)
    (small : Q^10 < Q^6 + Q^2) (use : UsesOnly s D) (acc : Accurate D Q (Q^5))
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) : ({x,y,z} : Set V) ∈ s := by
  by_contra miss
  have h := lower hn hq (one_le_pow₀ hq) xy xz yz miss use acc
  have bad := (Real.sqrt_le_iff.mp h).2
  rw [← pow_mul] at bad
  exact small.not_ge bad

end TripleReports.Omit
