import PlanarHull.ApproxSquare
import PlanarHull.Window
import PlanarHull.UnitGraph
import Mathlib.Tactic.FieldSimp

/-! # Every local hull at a grid center approaches a square -/


namespace PlanarHull
noncomputable section


open Filter Topology
namespace SquareFit

theorem interval {I : Type} (n : ℕ) (a R : I → ℝ)
    (inside : ∀ i, |a i| ≤ n) (pos : ∀ i, 0 ≤ R i)
    (ok : ∀ i j, |a i - a j| ≤ R i + R j) :
    ∃ x : ℝ, |x| ≤ n ∧ ∀ i, |x-a i| ≤ R i := by
  let S := insert (-(n:ℝ)) (Set.range fun i => a i - R i)
  have ne : S.Nonempty := ⟨_,Set.mem_insert _ _⟩
  have bd : (n:ℝ) ∈ upperBounds S := by
    rintro _ (rfl|⟨i,rfl⟩)
    · linarith [Nat.cast_nonneg (α := ℝ) n]
    linarith [(abs_le.mp (inside i)).2,pos i]
  refine ⟨sSup S,abs_le.mpr ⟨le_csSup ⟨_,bd⟩ (Set.mem_insert _ _),csSup_le ne bd⟩,?_⟩
  intro i
  have le : sSup S ≤ a i + R i := by
    apply csSup_le ne
    rintro _ (rfl|⟨j,rfl⟩)
    · linarith [(abs_le.mp (inside i)).1,pos i]
    linarith [(abs_le.mp (ok j i)).2]
  have lo : a i - R i ≤ sSup S :=
    le_csSup ⟨_,bd⟩ (Set.mem_insert_of_mem _ (Set.mem_range_self i))
  rw [abs_le]
  constructor <;> linarith

def d {n : ℕ} (x y : square n) := Dist.dist x.val y.val

theorem met (n : ℕ) : Metric (@d n) :=
  ⟨fun _ => _root_.dist_self _, fun _ _ => _root_.dist_comm ..,
    fun _ _ _ => _root_.dist_triangle ..⟩

theorem hyp (n : ℕ) : Hyperconvex (@d n) := by
  intro I z R pos ok
  have eq (i j : I) := ok i j
  simp only [d,Prod.dist_eq,Real.dist_eq,max_le_iff] at eq
  obtain ⟨x,xn,hx⟩ := interval n (fun i => (z i).val.1) R (fun i => (z i).property.1)
    pos (fun i j => (eq i j).1)
  obtain ⟨y,yn,hy⟩ := interval n (fun i => (z i).val.2) R (fun i => (z i).property.2)
    pos (fun i j => (eq i j).2)
  refine ⟨⟨(x,y),xn,yn⟩,fun i => ?_⟩
  simp only [d,Prod.dist_eq,Real.dist_eq]
  exact max_le (hx i) (hy i)

open Subdivision

variable {w : ℤ → ℕ} {ω : ℕ → ℝ}

def localGap (w : ℤ → ℕ) (p : Pt) (n : ℕ) :=
  Compare.gh (@localDist _ (Compare.inside distance (V.old (w := w) p) n)) (@d n)

theorem estimate (nn : ∀ k, 0 ≤ ω k) (mono : Monotone ω)
    (upper : ∀ x y, dist w x y ≤ (man x y:ℝ)+1+ω (man x y))
    (p : Pt) (n : ℕ) :
    localGap w p n ≤ 3 * (3 + ω (2*n)) := by
  obtain ⟨F,err,dense⟩ := window nn mono upper p n
  let A := Compare.ball distance (V.old (w := w) p) n
  let q (v : A) := (within p v.val).choose
  have h (v : A) := (within p v.val).choose_spec
  let f (v : A) : Compare.ball (dist w) p n := ⟨q v,(h v).1.trans v.property⟩
  have near (v : A) : distance (V.old (q v)) v.val ≤ 1 := (h v).2.1
  have : Nonempty (square n) := ⟨⟨(0,0),by simp⟩⟩
  have := Compare.inhabited (metric w) (V.old p) n
  apply approx_square_bound (Compare.metric (metric w) _ _) (met n) (hyp n)
    (add_nonneg (by norm_num) (nn (2*n))) (F ∘ f)
  · intro x y
    have g := err (f x) (f y)
    change |dist w (q x) (q y) - d (F (f x)) (F (f y))| ≤ _ at g
    rw [← iso,abs_le] at g
    change |distance x.val y.val - d (F (f x)) (F (f y))| ≤ _
    let m := metric w
    rw [abs_le]
    constructor <;> linarith [g.1,g.2,near x,near y,
      m.tri (V.old (q x)) x.val (V.old (q y)),m.tri x.val y.val (V.old (q y)),
      m.tri x.val (V.old (q x)) y.val,m.tri (V.old (q x)) (V.old (q y)) y.val,
      m.sym (V.old (q x)) x.val,m.sym (V.old (q y)) y.val]
  intro z
  obtain ⟨u,hu⟩ := dense z
  let v : A := ⟨V.old u.val,(iso w _ _).trans_le u.property⟩
  have eq : f v = u := Subtype.ext ((h v).2.2 u.val rfl)
  exact ⟨v,by rw [Function.comp_apply,eq];exact hu⟩

/-- For any sequence of original centers, the normalized Gromov–Hausdorff
distance from the local hull to the square tends to zero. -/
theorem convergence (nn : ∀ k, 0 ≤ ω k) (mono : Monotone ω)
    (upper : ∀ x y, dist w x y ≤ (man x y:ℝ)+1+ω (man x y))
    (sub : Tendsto (fun k : ℕ => ω k / (k:ℝ)) atTop (𝓝 0)) (p : ℕ → Pt) :
    Tendsto (fun n => localGap w (p n) n / n) atTop (𝓝 0) := by
  have twice : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by dsimp;omega) tendsto_id
  have bound : Tendsto (fun n : ℕ => 3 * (3 + ω (2*n)) / (n:ℝ)) atTop (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := (9:ℝ))).div_atTop
      tendsto_natCast_atTop_atTop).add ((sub.comp twice).const_mul 6)
    rw [mul_zero,zero_add] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Function.comp_apply,Nat.cast_mul,Nat.cast_ofNat]
    have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
    field_simp
    ring
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds bound
  · intro n
    apply div_nonneg _ (Nat.cast_nonneg _)
    exact Real.sInf_nonneg fun _ h => h.1
  intro n
  exact div_le_div_of_nonneg_right (estimate nn mono upper _ _) (Nat.cast_nonneg _)

end SquareFit

end
end PlanarHull
