import PlanarHull.Correspondence
import PlanarHull.Cone

/-! # A uniform approximation of a grid ball by a square -/

namespace PlanarHull
noncomputable section

def square (n : ℕ) := {z : ℝ × ℝ // |z.1| ≤ (n:ℝ) ∧ |z.2| ≤ (n:ℝ)}

namespace Window

open Coordinates

private theorem rounding (a : ℝ) : ∃ t : ℤ, |(t:ℝ)| ≤ |a| ∧ |a-t| ≤ 1 := by
  rcases le_total 0 a with ha | ha
  · have b := Int.floor_le a
    have c := Int.lt_floor_add_one a
    have d : (0:ℝ) ≤ ⌊a⌋ := by exact_mod_cast Int.floor_nonneg.mpr ha
    refine ⟨⌊a⌋, ?_, ?_⟩
    · rwa [abs_of_nonneg d,abs_of_nonneg ha]
    rw [abs_le]
    constructor <;> linarith
  have b := Int.floor_le (-a)
  have c := Int.lt_floor_add_one (-a)
  have d : (0:ℝ) ≤ ⌊-a⌋ := by exact_mod_cast Int.floor_nonneg.mpr (neg_nonneg.mpr ha)
  refine ⟨-⌊-a⌋, ?_, ?_⟩
  · rwa [Int.cast_neg,abs_neg,abs_of_nonneg d,abs_of_nonpos ha]
  rw [Int.cast_neg,abs_le]
  constructor <;> linarith

private theorem shrink {a R d : ℝ} (hr : 0 ≤ R) (hd : 0 ≤ d)
    (ha : |a| ≤ R+d) : ∃ b : ℝ, |b| ≤ R ∧ |a-b| ≤ d := by
  rw [abs_le] at ha
  rcases le_total a (-R) with lo|lo
  · exact ⟨-R,by simp [abs_of_nonneg hr],abs_le.mpr ⟨by linarith,by linarith⟩⟩
  rcases le_total a R with hi|hi
  · exact ⟨a,abs_le.mpr ⟨lo,hi⟩,by simpa⟩
  exact ⟨R,(abs_of_nonneg hr).le,abs_le.mpr ⟨by linarith, by linarith⟩⟩

private def axes (p x : Pt) : ℝ × ℝ :=
  rotate ((x.1:ℝ) - p.1) ((x.2:ℝ) - p.2)

private theorem center (p : Pt) : axes p p = (0,0) := by simp [axes,rotate]

private theorem axis_dist (p x y : Pt) :
    Dist.dist (axes p x) (axes p y) = (man x y : ℝ) := by
  have cast (z : ℤ) : (z.natAbs : ℝ) = |(z:ℝ)| := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  rw [axes,axes,rotate_dist,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,
    man,Nat.cast_add,cast,cast,Int.cast_sub,Int.cast_sub]

private theorem norm (p x : Pt) :
    max |(axes p x).1| |(axes p x).2| = (man x p : ℝ) := by
  have h := axis_dist p x p
  rw [center,Prod.dist_eq,Real.dist_eq,Real.dist_eq] at h
  simpa using h

/-- Round the inverse coordinates of a point in a square of radius R.
Rounding toward zero never increases the sum norm. -/
private theorem lattice (p : Pt) {a b R : ℝ} (ha : |a| ≤ R) (hb : |b| ≤ R) :
    ∃ q : Pt, (man q p : ℝ) ≤ R ∧ Dist.dist (a,b) (axes p q) ≤ 2 := by
  let u := (a+b)/2
  let v := (a-b)/2
  have eq : rotate u v = (a,b) := by
    apply Prod.ext <;> dsimp [rotate,u,v] <;> linarith
  have sum : |u|+|v| ≤ R := by
    have h := rotate_dist u v 0 0
    rw [eq,Prod.dist_eq, Real.dist_eq,Real.dist_eq] at h
    have t : max |a| |b| = |u|+|v| := by simpa [rotate] using h
    exact t ▸ max_le ha hb
  obtain ⟨i,si,ri⟩ := rounding u
  obtain ⟨j,sj,rj⟩ := rounding v
  let q : Pt := (p.1+i,p.2+j)
  have qeq : axes p q = rotate i j := by simp [q,axes]
  refine ⟨q,?_,?_⟩
  · rw [← axis_dist p q p,qeq,center,show ((0,0) : ℝ × ℝ) = rotate 0 0 by simp [rotate],
      rotate_dist,sub_zero,sub_zero]
    exact (add_le_add si sj).trans sum
  rw [← eq,qeq,rotate_dist]
  linarith only [ri,rj]

end Window

open Window in
/-- Rotating the original ball gives a map into the square with uniform
bounds on both distortion and density, for every center. -/
theorem window {w : ℤ → ℕ} {ω : ℕ → ℝ}
    (nn : ∀ k, 0 ≤ ω k) (mono : Monotone ω)
    (upper : ∀ x y, dist w x y ≤ (man x y:ℝ)+1+ω (man x y))
    (p : Pt) (n : ℕ) :
    ∃ F : Compare.ball (dist w) p n → square n,
      (∀ x y, |Compare.inside (dist w) p n x y - Dist.dist (F x).val (F y).val| ≤ 1 + ω (2*n)) ∧
      ∀ z : square n, ∃ x, Dist.dist z.val (F x).val ≤ 3 + ω (2*n) := by
  have inside (x : Compare.ball (dist w) p n) :
      |(axes p x.val).1| ≤ (n:ℝ) ∧ |(axes p x.val).2| ≤ (n:ℝ) := by
    rw [← max_le_iff,norm]
    exact (dist_ge w x.val p).trans x.property
  refine ⟨fun x => ⟨axes p x.val,inside x⟩,?_,?_⟩
  · intro x y
    have lo := dist_ge w x.val y.val
    have diam := Compare.diameter (gridMetric w) p n x y
    unfold Compare.inside at diam
    have inrange : man x.val y.val ≤ 2*n := by exact_mod_cast lo.trans diam
    dsimp only [Compare.inside]
    rw [axis_dist,abs_of_nonneg (sub_nonneg.mpr lo)]
    linarith only [upper x.val y.val,mono inrange]
  intro z
  let d := 1 + ω (2*n)
  let R := max 0 ((n:ℝ) - d)
  have hr : 0 ≤ R := le_max_left _ _
  have hd : 0 ≤ d := add_nonneg zero_le_one (nn _)
  have size : (n:ℝ) ≤ R+d := sub_le_iff_le_add.mp (le_max_right _ _)
  obtain ⟨a,ha,ea⟩ := shrink hr hd (z.property.1.trans size)
  obtain ⟨b,hb,eb⟩ := shrink hr hd (z.property.2.trans size)
  obtain ⟨q,small,close⟩ := lattice p ha hb
  have mem : dist w q p ≤ n := by
    rcases le_total d (n:ℝ) with h|h
    · rw [show R = (n:ℝ)-d from max_eq_right (sub_nonneg.mpr h)] at small
      have short : man q p ≤ n := by exact_mod_cast small.trans (sub_le_self _ hd)
      have budget := mono (show man q p ≤ 2*n by omega)
      unfold d at small
      linarith only [upper q p,small,budget]
    rw [show R = 0 from max_eq_left (sub_nonpos.mpr h)] at small
    have zero : man q p ≤ 0 := by exact_mod_cast small
    unfold man at zero
    have same : q = p := Prod.ext (by omega) (by omega)
    rw [same,dist_self]
    exact Nat.cast_nonneg _
  refine ⟨⟨q,mem⟩,?_⟩
  have move : Dist.dist z.val (a,b) ≤ d := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    exact max_le ea eb
  change Dist.dist z.val (axes p q) ≤ _
  apply (_root_.dist_triangle _ (a,b) _).trans
  unfold d at move
  linarith only [move,close]

end
end PlanarHull
