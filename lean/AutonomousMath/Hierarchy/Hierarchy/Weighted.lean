import Hierarchy.Choices
import Hierarchy.Combine

/-! The weighted comparison, including zero-weight vertices and paths
passing through arbitrary unweighted parts of the graph. -/
namespace Hierarchy
open Finset
variable {V : Type*} [DecidableEq V]
variable (G : SimpleGraph V) (L : V → Finset V) (w c : V → ℝ)
variable {N : Finset V}

theorem separates (nj : ¬ Together G N) :
    ∃ A B, A ⊂ N ∧ B ⊂ N ∧ Disjoint A B ∧ N = A ∪ B ∧
      ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y := by
  unfold Together at nj
  push Not at nj
  obtain ⟨x,hx,y,hy,nr⟩ := nj
  obtain ⟨A,p,ha⟩ := exists_piece G hx
  have ya : y ∉ A := fun h => nr ((p.joined x ha y h).mono p.sub)
  exact ⟨A,N \ A,⟨p.sub,fun h => ya (h hy)⟩,
    ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hx)).2 ha⟩,disjoint_sdiff,
    (union_sdiff_of_subset p.sub).symm, fun a u b v e =>
      (mem_sdiff.mp v).2 (p.closed a u b (mem_sdiff.mp v).1 e)⟩

omit [DecidableEq V] in
theorem light_child {A : Finset V} {m : ℝ}
    (h : Light G w N m) (ha : A ⊆ N) (closed : ClosedIn G N A) :
    Light G w A m := by
  intro U hu
  apply h
  exact ⟨hu.sub.trans ha,hu.ne,hu.joined,fun x hx y hy e =>
    hu.closed x hx y (closed x (hu.sub hx) y hy e) e⟩

theorem scale_mono (hw : ∀ i, 0 ≤ w i) (hc : ∀ i, 0 ≤ c i) {a b : ℝ} (hab : a ≤ b) :
    budget (mass G L w c) (best G L w c) N a ≤
      budget (mass G L w c) (best G L w c) N b := by
  unfold budget
  apply add_le_add le_rfl
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
    best_mono G L w c hw hc (Subset.refl _)
      (mul_le_mul_of_nonneg_right hab (pow_nonneg (by norm_num) i))) (by norm_num)

variable [Fintype V]

omit [Fintype V] in
private theorem proper {S : Finset V} (s : S ⊆ N) (hn : S ≠ ∅) : N \ S ⊂ N := by
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hn
  exact ⟨sdiff_subset,fun h => (mem_sdiff.mp (h (s hi))).2 hi⟩

theorem weighted_budget (hw : ∀ i, 0 ≤ w i) (hc : ∀ i, 0 < c i)
    (cov : Covers G L w univ) (N : Finset V) (m : ℝ) (hm : Light G w N m) :
    Achieve G w c N (budget (mass G L w c) (best G L w c) N m) := by
  classical
  have hc' (i) := (hc i).le
  induction N using Finset.strongInductionOn generalizing m with
  | _ N ih =>
    by_cases e : price w N = 0
    · exact (Achieve.zero hw e).mono
        (budget_nonneg (mass_nn G L w c hw hc' N) (best_nn G L w c N))
    have pos := lt_of_le_of_ne (price_nn hw N) (Ne.symm e)
    have ne : N.Nonempty := nonempty_iff_ne_empty.mpr (fun h => e (by simp [h,price]))
    by_cases j : Together G N
    · have p : Piece G N N := ⟨Subset.refl _,ne,j,fun _ _ _ hy _ => hy⟩
      have covN : Covers G L w N := fun x _ px y _ py path =>
        cov x (mem_univ _) px y (mem_univ _) py
          (path.mono (sdiff_subset_sdiff (subset_univ _) (Subset.refl _)))
      apply Achieve.mono _ (scale_mono G L w c hw hc' (hm N p))
      by_cases st : ∀ z, mass G L w c N - mass G L w c (N \ (N ∩ L z)) ≤
          price w N * price c (N ∩ L z)
      · obtain ⟨S,hs⟩ := cheapest_exists G L w c hw hc' pos j covN
        have sub : S ⊆ N := by
          obtain ⟨x,_,y,_,rfl⟩ := hs.1
          exact barrier_sub G L N x y
        have sub' : N \ S ⊂ N := by
          refine proper sub (fun h => ?_)
          have lt := hs.2.1
          rw [h,sdiff_empty] at lt
          linarith only [lt N p,pos]
        have a := Achieve.delete hw hc sdiff_subset (ih _ sub' _ hs.2.1)
        rw [Finset.sdiff_sdiff_eq_self sub] at a
        exact a.mono (cheaper_budget G L w c hw hc' pos j covN hs
          (stable_connected G L w c j st))
      · push Not at st
        obtain ⟨z,hz⟩ := st
        let S := N ∩ L z
        have sub : S ⊆ N := inter_subset_left
        have sub' : N \ S ⊂ N := by
          refine proper sub (fun h => ?_)
          change price w N * price c S < mass G L w c N - mass G L w c (N \ S) at hz
          simp [h,price] at hz
        have hl : Light G w (N \ S) (price w N) :=
          fun _ hu => price_mono hw (hu.sub.trans sdiff_subset)
        have a := Achieve.delete hw hc sdiff_subset (ih _ sub' _ hl)
        rw [Finset.sdiff_sdiff_eq_self sub] at a
        exact a.mono (budget_paid (le_sub_iff_add_le.mp hz.le)
          (fun _ => best_mono G L w c hw hc' sdiff_subset le_rfl))
    · obtain ⟨A,B,sa,sb,hd,he,sep⟩ := separates G j
      have ca : ClosedIn G N A := by
        intro x hx y hy g
        rw [he] at hy
        exact (mem_union.mp hy).resolve_right (fun h => sep x hx y h g)
      have cb : ClosedIn G N B := by
        intro x hx y hy g
        rw [he] at hy
        exact (mem_union.mp hy).resolve_left (fun h => sep y h x hx g.symm)
      exact (Achieve.split hw hc hd he sep (ih A sa m (light_child G w hm sa.1 ca))
        (ih B sb m (light_child G w hm sb.1 cb))).mono
          (budget_split le_rfl le_rfl
            (by rw [he,mass_add G L w c hd sep])
            (best_split G L w c hw hc' sa.1 sb.1 hd sep))

/-- Every nonnegative demand vector admits a strict hierarchy with
weighted cost at most 20289 times the supplied row cost. Only pairs
with positive demand have to be covered. -/
theorem weighted (hw : ∀ x, 0 ≤ w x) (hc : ∀ x, 0 < c x)
    (cov : Covers G L w univ) :
    Achieve G w c univ (20289 * ∑ x, w x * price c (L x)) := by
  have hc' (i) := (hc i).le
  have h : Light G w univ (price w univ) := fun _ hu => price_mono hw hu.sub
  refine (weighted_budget G L w c hw hc cov _ _ h).mono
    ((budget_le (best_le G L w c hw hc' univ)).trans ?_)
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (price_mono hc' inter_subset_left) (hw x)) (by norm_num)

end Hierarchy
