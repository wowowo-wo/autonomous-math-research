import PlanarHull.Profiles
import PlanarHull.Plane
import Mathlib.Data.Fintype.Prod

/-! # Unbounded dimension in a single grid hull -/


namespace PlanarHull
noncomputable section


variable {I A : Type*} [Fintype I] [Nonempty I] {n : ℕ} {w : ℤ → ℕ} {r : A → A → ℝ}

theorem Metric.nonneg (m : Metric r) (a b : A) : 0 ≤ r a b := by
  linarith [m.tri a b a,m.diag a,m.sym b a]

theorem Band.box (B : Band w (2*n*(2*n))) (size : Fintype.card I ≤ n)
    (m : Metric r) (z : A → I → ℝ) (coord : ∀ a i, 0 ≤ z a i ∧ z a i ≤ n)
    (diff : ∀ a b i, |z a i - z b i| ≤ r a b)
    (exactly : ∀ a b, ∃ i, |z a i - z b i| = r a b) :
    ∃ F : A → Pt → ℝ, Isometric w r F := by
  have bd (a b : A) (t : Index (2*n*(2*n))) :
      Profile.encode n (z a) t ≤ Profile.encode n (z b) t + r a b := by
    apply Profile.bound (m.nonneg a b)
    intro i
    linarith [(abs_le.mp (diff a b i)).2]
  have all (a b : A) (t : Index (2*n*(2*n))) :
      |Profile.encode n (z a) t - Profile.encode n (z b) t| ≤ r a b := by
    rw [abs_le]
    constructor <;> linarith [bd a b t,bd b a t,m.sym a b]
  have tight (a b : A) : ∃ t, |Profile.encode n (z a) t - Profile.encode n (z b) t| = r a b := by
    obtain ⟨i,e⟩ := exactly a b
    refine ⟨Profile.site n size i,?_⟩
    rw [Profile.sample size (coord a),Profile.sample size (coord b),add_sub_add_left_eq_sub,e]
  obtain ⟨F,h,_⟩ := B.realize m (fun a => Profile.encode n (z a))
    (fun a => Profile.slope n (z a)) all tight
  exact ⟨F,h⟩

/-- The same grid works for all finite metric spaces, with no rescaling. -/
theorem contains_finite (bands : ∀ k : ℕ, 0 < k → Nonempty (Band w (k*k)))
    [Finite A] (m : Metric r) : ∃ F : A → Pt → ℝ, Isometric w r F := by
  classical
  cases isEmpty_or_nonempty A with
  | inl empty =>
    exact ⟨fun _ _ => 0,fun a => isEmptyElim a,fun a => isEmptyElim a⟩
  | inr ne =>
    let := Fintype.ofFinite A
    obtain ⟨R,bound⟩ := (Set.finite_range (fun p : A × A => r p.1 p.2)).bddAbove
    obtain ⟨s,hs⟩ := exists_nat_gt R
    let k := Fintype.card A + s
    have hp : 0 < k := Nat.add_pos_left Fintype.card_pos _
    obtain ⟨B⟩ := bands (2*k) (by omega)
    apply B.box (I := A) (Nat.le_add_right _ _) m r
    · intro a i
      refine ⟨m.nonneg a i,?_⟩
      have h : r a i ≤ R := bound ⟨(a,i),rfl⟩
      exact h.trans (hs.le.trans (by exact_mod_cast (show s ≤ k by omega)))
    · intro a b i
      rw [abs_le]
      constructor <;> linarith [m.tri a b i,m.tri b a i,m.sym a b]
    intro a b
    exact ⟨b,by rw [m.diag,sub_zero,abs_of_nonneg (m.nonneg _ _)]⟩

end
end PlanarHull
