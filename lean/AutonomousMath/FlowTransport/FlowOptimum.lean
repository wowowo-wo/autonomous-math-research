import FlowProjection
import FlowLP

/-! Rational attainment for a finite rational LP with a real optimizer.
Choose a rational projection that moves every slack by at most its own
value. The reflection about the optimizer is then feasible as well. -/
namespace FlowLP
open Finset FlowRational FlowLift
variable {D I : Type} [Fintype D] [Fintype I]

theorem rational_optimum (A : I → D → ℚ) (b : I → ℚ) (c : D → ℚ)
    (x : D → ℝ) (hx : ∀ i, dot (A i) x ≤ b i)
    (hmax : ∀ z, (∀ i, dot (A i) z ≤ b i) → dot c z ≤ dot c x) :
    ∃ y : D → ℚ, (∀ i, dot (A i) (fun j => y j) ≤ b i) ∧
      dot c (fun j => y j) = dot c x := by
  classical
  let s (i : I) := (b i : ℝ) - dot (A i) x
  have hs (i) : 0 ≤ s i := sub_nonneg.mpr (hx i)
  have aux (i) : ∃ q : ℚ, s i ≤ (q:ℝ) ∧ (q:ℝ) ≤ s i + s i := by
    rcases (hs i).eq_or_lt with h|h
    · exact ⟨0,by simp [← h]⟩
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (show s i < s i + s i by linarith)
    exact ⟨q,hq.le,hq'.le⟩
  choose q hq hq' using aux
  let T := univ.image s ∪ univ.image (fun i => (q i : ℝ) - s i)
  obtain ⟨π, hr, hf, hp, _⟩ := FlowRational.projection T
  choose y hy using fun j => hr (x j)
  let z := fun j => (y j : ℝ)
  have hd (u : D → ℚ) : π (dot u x) = dot u z := by
    unfold dot
    rw [map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_comm, project_mul π _ (show IsQ (u j) from ⟨_,rfl⟩), hy, mul_comm]
  have hsπ (i) : π (s i) = (b i : ℝ) - dot (A i) z := by
    unfold s
    rw [
      map_sub, hd, hf _ ⟨b i,rfl⟩]
  have hz (i) : dot (A i) z ≤ b i := by
    apply sub_nonneg.mp
    rw [← hsπ]
    exact hp _ (mem_union_left _ (mem_image_of_mem s (mem_univ i))) (hs i)
  let w := fun j => x j + x j - z j
  have hw (u : D → ℚ) : dot u w = dot u x + dot u x - dot u z := by
    simp only [dot, w, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
  have hw' (i) : dot (A i) w ≤ b i := by
    have h := hp ((q i : ℝ) - s i) (mem_union_right _ (mem_image_of_mem
      (fun i => (q i : ℝ) - s i) (mem_univ i))) (sub_nonneg.mpr (hq i))
    rw [map_sub, hf _ ⟨q i, rfl⟩, hsπ] at h
    rw [hw]
    have hh := hq' i
    unfold s at hh
    linarith
  refine ⟨y, hz, (hmax z hz).antisymm ?_⟩
  have h := hmax w hw'
  rw [hw] at h
  change dot c x ≤ dot c z
  linarith


variable {A V E : Type} [Fintype A] [Fintype V] [Fintype E] [DecidableEq V]
variable (G : Graph A V E) (hi : Function.Injective G.label)
open FlowTrim FlowSelection

/-- Any rational objective with a violation admits a rational response
in the fixed budget polytope. -/
theorem rational_response (hc : ∀ x y, (G.network hi).Linked x y) (a : A)
    (q : E → ℚ) (hq : ∀ e, G.cap e = (q e : ℝ))
    (y : A → A → ℚ) (hy : ∀ i j, 0 ≤ y i j)
    {η : ℝ} (hη : 0 < η)
    (hfail : ¬ passes G (fun i j => (1+η)⁻¹ * (y i j : ℝ)))
    (hcuts : ∀ b, pairing (fun i j => (y i j : ℝ)) (fun i j =>
      ((G.network hi).phi (cut b))⁻¹ * cut b i j) ≤ 1) :
    ∃ s : Step G hi η, (∀ i j, s.y i j = (y i j : ℝ)) ∧
      ∀ i j, IsQ (s.d.d i j) := by
  let u : A → A → ℝ := fun i j => y i j
  obtain ⟨r, _, _, hv, hm, d, hd, he⟩ :=
    G.exists_violating_maximizer hi hc a u (1+η) (by linarith) hfail
  let x := fun z : V × V => d.d z.1 z.2
  have hx := (unit_ball G q hq x).mpr ⟨d, fun _ _ => rfl, he.le⟩
  have heq : dot (objective G y) x = pairing u r := by
    rw [objective_eq G y x d (fun _ _ => rfl)]
    simp only [bill, pairing, u, hd]
  have hmax (z) (hz : ∀ i, dot (matrix G q i) z ≤ rhs i) :
      dot (objective G y) z ≤ dot (objective G y) x := by
    obtain ⟨t,ht,hu⟩ := (unit_ball G q hq z).mp hz
    rw [heq, objective_eq _ _ _ _ ht]
    exact hm _ (t.isPseudo.pull G.label)
      (((G.network hi).phi_le_cost ((G.network hi).restrict_extends t.isPseudo)).trans hu)
  obtain ⟨z,hz,hobj⟩ := rational_optimum _ _ _ x hx hmax
  obtain ⟨s,hs,hz'⟩ := greedy_step G q hi hc a hq y hy _ hz
    (fun w hw => (hmax w hw).trans_eq hobj.symm) hη
    (hv.trans_eq (hobj.trans heq).symm) hcuts
  exact ⟨s,hs,fun i j => ⟨z (i,j),hz' i j⟩⟩

#print axioms rational_optimum
#print axioms rational_response
end FlowLP
