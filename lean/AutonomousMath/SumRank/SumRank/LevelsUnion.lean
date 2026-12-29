import SumRank.LevelsBase

/-! # Unbounded union of the scaled copies

Two matched pairs in a unique optimum must compose in at least one
order on the set of levels. Otherwise their transposition attains the
sum of the four radii. In particular all pairs staying in a level
belong to the same level, and only two other pairs can occur with them.
-/

namespace SumRank.Levels
noncomputable section
open Finset
open scoped Classical

variable {n m r : ℕ} {A : Fin n → Fin n → ℝ}

abbrev Point (n : ℕ) := ℕ × Vertex n

def rad (k : ℕ) : ℝ := (k:ℝ) + 1

theorem rad_pos (k : ℕ) : 0 < rad k := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one

def dist (A : Fin n → Fin n → ℝ) (x y : Point n) :=
  if x.1 = y.1 then rad x.1 * base A x.2 y.2 else rad x.1 + rad y.1

theorem dist_bound (o : Orientation A) (x y : Point n) :
    dist A x y ≤ rad x.1 + rad y.1 := by
  rw [dist]
  split
  · rename_i h
    rw [← h,← mul_two]
    exact mul_le_mul_of_nonneg_left (upper o _ _) (rad_pos _).le
  exact le_rfl

theorem dist_nn (o : Orientation A) (x y : Point n) : 0 ≤ dist A x y := by
  rw [dist]
  split
  · exact mul_nonneg (rad_pos _).le ((base_metric o).nn _ _)
  exact add_nonneg (rad_pos _).le (rad_pos _).le

theorem metric (o : Orientation A) : Metric (dist A) where
  diag x := by simp [dist,diag]
  symm x y := by
    by_cases same : x.1 = y.1
    · rw [dist,dist,ite_eq_left same,ite_eq_left same.symm,same,symm A]
    rw [dist,dist,ite_eq_right same,ite_eq_right (Ne.symm same),add_comm]
  pos := by
    intro x y ne
    rw [dist]
    split
    · rename_i same
      exact mul_pos (rad_pos _) ((base_metric o).pos (fun h => ne (Prod.ext same h)))
    exact add_pos (rad_pos _) (rad_pos _)
  tri x y z := by
    by_cases a : x.1 = y.1
    · by_cases b : y.1 = z.1
      · calc
          _ = rad x.1 * base A x.2 z.2 := ite_eq_left (a.trans b)
          _ ≤ rad x.1 * (base A x.2 y.2 + base A y.2 z.2) :=
            mul_le_mul_of_nonneg_left ((base_metric o).tri _ _ _) (rad_pos _).le
          _ = _ := by
            rw [mul_add,dist,dist,ite_eq_left a,ite_eq_left b,a]
      have c : x.1 ≠ z.1 := fun h => b (a.symm.trans h)
      have eq : dist A x z = dist A y z := by
        rw [dist,dist,ite_eq_right c,ite_eq_right b,a]
      exact eq.trans_le (le_add_of_nonneg_left (dist_nn o _ _))
    by_cases b : y.1 = z.1
    · have c : x.1 ≠ z.1 := fun h => a (h.trans b.symm)
      have eq : dist A x z = dist A x y := by
        rw [dist,dist,ite_eq_right c,ite_eq_right a,b]
      exact eq.trans_le (le_add_of_nonneg_right (dist_nn o _ _))
    refine (dist_bound o x z).trans ?_
    rw [dist,dist,ite_eq_right a,ite_eq_right b]
    linarith only [rad_pos y.1]

private theorem meet (o : Orientation A) (x y : Fin m → Point n)
    (gap : Gap (fun i j => dist A (x i) (y j)) 0) (i j : Fin m) (ne : i ≠ j) :
    (x i).1 = (y j).1 ∨ (x j).1 = (y i).1 := by
  by_contra! bad
  have sw := gap.swap ne
  have a : dist A (x i) (y j) = rad (x i).1 + rad (y j).1 := ite_eq_right bad.1
  have b : dist A (x j) (y i) = rad (x j).1 + rad (y i).1 := ite_eq_right bad.2
  unfold loss at sw
  linarith only [sw,a,b,dist_bound o (x i) (y i),dist_bound o (x j) (y j)]

private theorem others {p q : Fin m → ℕ}
    (touch : ∀ i j, i ≠ j → p i = q j ∨ p j = q i)
    (i : Fin m) (S : Finset (Fin m)) (absent : i ∉ S)
    (diff : ∀ j ∈ S, p j ≠ q j) : S.card ≤ 2 := by
  let first j := p j = q i
  have a : (S.filter first).card ≤ 1 := by
    apply card_le_one.mpr
    intro j hj k hk
    obtain ⟨mj,rj⟩ := mem_filter.mp hj
    obtain ⟨mk,rk⟩ := mem_filter.mp hk
    have same : p j = p k := Eq.trans rj (Eq.symm rk)
    by_contra ne
    rcases touch j k ne with e|e
    · exact diff k mk (same.symm.trans e)
    exact diff j mj (same.trans e)
  have b : (S.filter fun j => ¬first j).card ≤ 1 := by
    have head (j) (hj : j ∈ S.filter fun j => ¬first j) : p i = q j :=
      (touch i j (fun eq => absent (eq.symm ▸ (mem_filter.mp hj).1))).resolve_right
        (mem_filter.mp hj).2
    apply card_le_one.mpr
    intro j hj k hk
    have same := (head j hj).symm.trans (head k hk)
    by_contra ne
    rcases touch j k ne with e|e
    · exact diff j (mem_filter.mp hj).1 (e.trans same.symm)
    exact diff k (mem_filter.mp hk).1 (e.trans same)
  have parts := card_filter_add_card_filter_not (s := S) first
  omega

theorem rank_bound (o : Orientation A) (rank : ¬ Minor A (r+1) 0)
    (x y : Fin m → Point n) (gap : Gap (fun i j => dist A (x i) (y j)) 0) :
    m ≤ 2*r + 4 := by
  let p i := (x i).1
  let q i := (y i).1
  have touch : ∀ i j, i ≠ j → p i = q j ∨ p j = q i := meet o x y gap
  let loop i := p i = q i
  let S := univ.filter loop
  by_cases live : S.Nonempty
  · obtain ⟨i,hi⟩ := live
    have stay : p i = q i := (mem_filter.mp hi).2
    have loc (j) (hj : j ∈ S) : p j = p i ∧ q j = p i := by
      have stay' : p j = q j := (mem_filter.mp hj).2
      by_cases eq : j = i
      · subst j
        exact ⟨rfl,stay.symm⟩
      rcases touch j i eq with e|e
      · exact ⟨e.trans stay.symm,stay'.symm.trans (e.trans stay.symm)⟩
      exact ⟨stay'.trans e.symm,e.symm⟩
    have local_n : S.card ≤ 2*r+2 := by
      refine gap.block (base_rank o rank) S (fun j => (x j).2) (fun j => (y j).2)
        (u := 0) (rad_pos (p i)) ?_
      intro j hj k hk
      have same : (x j).1 = (y k).1 := (loc j hj).1.trans (loc k hk).2.symm
      rw [dist,ite_eq_left same,zero_add]
      exact congrArg (fun t => rad t * base A (x j).2 (y k).2) (loc j hj).1
    let T := univ.filter fun j => ¬loop j
    have remote : T.card ≤ 2 := others touch i T
      (fun h => (mem_filter.mp h).2 stay) (fun _ h => (mem_filter.mp h).2)
    have total : S.card + T.card = m := by
      simpa only [card_univ,Fintype.card_fin] using card_filter_add_card_filter_not
        (s := univ) loop
    omega
  by_cases small : m = 0
  · omega
  let i : Fin m := ⟨0,by omega⟩
  have off (j : Fin m) : p j ≠ q j := fun eq =>
    live ⟨j,mem_filter.mpr ⟨mem_univ _,eq⟩⟩
  have remote := others touch i (univ.erase i) (notMem_erase _ _) (fun j _ => off j)
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at remote
  omega

theorem dist_rank (o : Orientation A) (rank : ¬ Minor A (r+1) 0) :
    ¬ Minor (dist A) (2*r+4+1) 0 := by
  rintro ⟨x,y,gap⟩
  exact (Nat.not_succ_le_self _) (rank_bound o rank x y gap)

end
end SumRank.Levels
