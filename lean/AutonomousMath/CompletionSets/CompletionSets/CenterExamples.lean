import CompletionSets.CenterWidth

/-! # Sharpness at every cardinality

The lower bound is attained by uniform intervals. For the upper bound,
take unit spacing on a line and permit every distance to decrease by one.
Compressing any single gap realizes the lower endpoints in the limit.
-/

namespace CompletionSets.Center
noncomputable section
open scoped Classical

namespace Example

variable {n : ℕ} {a i j : Fin n} {t : ℝ}

def uniform (t : ℝ) : Table (Fin n) := fun i j => if i = j then 0 else t

private theorem uniform_strict (n : ℕ) (ht : 0 < t) : Strict (uniform (n := n) t) where
  nn x y := by unfold uniform; split <;> first | exact le_rfl | exact ht.le
  diag x := by simp [uniform]
  symm x y := by simp [uniform,eq_comm]
  tri x y z := by
    by_cases l : x = y
    · simp [l,uniform]
    by_cases r : y = z
    · simp [r,uniform]
    rw [uniform,uniform,uniform,ite_eq_right l,ite_eq_right r]
    split <;> linarith
  pos := by
    intro x y h
    simpa only [uniform,ite_eq_right h] using ht

theorem flat (hn : 2 ≤ n) :
    Sharp (uniform (n := n) 1) (uniform 2) ∧
    ExactWidth (uniform (n := n) 1) (uniform 2) 1 ∧
    radius (uniform (n := n) 1) (uniform 2) = 1/2 := by
  have le (x y : Fin n) : uniform 1 x y ≤ uniform 2 x y := by
    unfold uniform
    split <;> norm_num
  have B : Sharp (uniform (n := n) 1) (uniform 2) := by
    refine ⟨⟨uniform_strict _ (by norm_num),fun x y => ⟨le x y,le_rfl⟩⟩,?_⟩
    exact fun _ _ _ h => h _ ⟨uniform_strict _ zero_lt_one,fun x y => ⟨le_rfl,le x y⟩⟩
  have w : ExactWidth (uniform (n := n) 1) (uniform 2) 1 := by
    refine ⟨⟨zero_le_one,?_⟩,⟨⟨0,by omega⟩,⟨1,by omega⟩,?_⟩⟩
    · intro x y
      unfold uniform
      split <;> norm_num
    norm_num [uniform,Fin.ext_iff]
  have center : Center (uniform (n := n) 1) (uniform 2) (1/2) (uniform (3/2)) := by
    refine of_bounds (by norm_num) (uniform_strict _ (by norm_num)) ?_
    intro x y
    unfold uniform
    split <;> norm_num
  exact ⟨B,w,le_antisymm (center.test B).radius_le (w.lower B)⟩

def pull (f : Fin n → ℝ) : Table (Fin n) := fun i j => |f i - f j|

private theorem pull_strict {f : Fin n → ℝ} (hf : StrictMono f) : Strict (pull f) where
  nn _ _ := abs_nonneg _
  diag _ := by simp [pull]
  symm _ _ := abs_sub_comm _ _
  tri _ _ _ := abs_sub_le _ _ _
  pos h := abs_sub_pos.mpr (hf.injective.ne h)

def line : Table (Fin n) := pull fun i => i.val

def low : Table (Fin n) := fun i j => max 0 (line i j - 1)

def move (a : Fin n) (t : ℝ) (i : Fin n) : ℝ :=
  (i.val:ℝ) - if i ≤ a then 0 else t

private theorem line_strict (n : ℕ) : Strict (line (n := n)) := by
  apply pull_strict
  intro x y h
  exact Nat.cast_lt.mpr h

private theorem line_eq (h : i ≤ j) : line i j = (j.val:ℝ) - i.val := by
  have e : (i.val:ℝ) ≤ j.val := Nat.cast_le.mpr h
  exact (abs_sub_comm _ _).trans (abs_of_nonneg (sub_nonneg.mpr e))

private theorem step (a : Fin n) (ht : t < 1) : StrictMono (move a t) := by
  intro x y h
  have gap : (x.val:ℝ)+1 ≤ y.val := by exact_mod_cast (show x.val+1 ≤ y.val from h)
  by_cases c : y ≤ a
  · simp only [move,ite_eq_left c,ite_eq_left (h.le.trans c)]
    linarith
  simp only [move,ite_eq_right c]
  split <;> linarith

private theorem diff (a : Fin n) (ht : t < 1) (h : i ≤ j) :
    pull (move a t) i j = move a t j - move a t i :=
  (abs_sub_comm _ _).trans (abs_of_nonneg (sub_nonneg.mpr ((step a ht).monotone h)))

private theorem between (a : Fin n) (nn : 0 ≤ t) (ht : t < 1) (h : i ≤ j) :
    low i j ≤ pull (move a t) i j ∧ pull (move a t) i j ≤ line i j := by
  have base := (pull_strict (step a ht)).nn i j
  refine ⟨max_le base ?_,?_⟩ <;>
    rw [line_eq h,diff a ht h] <;> unfold move <;>
    by_cases c : j ≤ a
  all_goals first
    | simp only [ite_eq_left c,ite_eq_left (h.trans c)]; linarith
    | simp only [ite_eq_right c]; split <;> linarith

private theorem shifted (a : Fin n) (nn : 0 ≤ t) (ht : t < 1) :
    Fits low line (pull (move a t)) := by
  have strict := pull_strict (step a ht)
  refine ⟨strict,?_⟩
  intro x y
  rcases le_total x y with h|h
  · exact between a nn ht h
  unfold low
  rw [(line_strict _).symm x y,strict.symm x y]
  exact between a nn ht h

private theorem top (n : ℕ) : Fits (low (n := n)) line line := by
  refine ⟨line_strict _,fun x y => ⟨?_,le_rfl⟩⟩
  exact max_le ((line_strict _).nn x y) (sub_le_self _ zero_le_one)

private theorem lower {b : ℝ} (h : i ≤ j) (test : ∀ d, Fits low line d → b ≤ d i j) :
    b ≤ low i j := by
  rcases h.eq_or_lt with eq|lt
  · subst j
    exact ((test line (top _)).trans_eq ((line_strict _).diag i)).trans (le_max_left _ _)
  apply le_trans _ (le_max_right 0 _)
  by_contra! fail
  let t := (1 + line i j - b)/2
  have nn : 0 ≤ t := by unfold t; linarith only [test line (top _)]
  have ht : t < 1 := by unfold t; linarith only [fail]
  have val := test _ (shifted i nn ht)
  rw [diff i ht lt.le,move,move,ite_eq_right lt.not_ge,ite_eq_left le_rfl] at val
  unfold t at val
  linarith only [val,fail,line_eq lt.le]

theorem sharp (n : ℕ) : Sharp (low (n := n)) line := by
  refine ⟨top n,?_⟩
  intro x y b test
  rcases le_total x y with h|h
  · exact lower h test
  have q := lower h (b := b) (fun d hd => (test d hd).trans_eq (hd.1.symm x y))
  unfold low at *
  rwa [(line_strict _).symm y x] at q

private theorem zero_path (x : ℕ) (hx : x < n) :
    Walk low (⟨0,by omega⟩ : Fin n) ⟨x,hx⟩ x 0 := by
  induction x with
  | zero => exact Walk.nil _
  | succ x ih =>
    let i : Fin n := ⟨x,by omega⟩
    let j : Fin n := ⟨x+1,hx⟩
    have l : i ≤ j := Nat.le_succ _
    have gap : low i j = 0 := by
      rw [low,line_eq l]
      change max 0 (((x+1:ℕ):ℝ) - x - 1) = 0
      rw [Nat.cast_succ]
      have aux : (x:ℝ) + 1 - x - 1 = 0 := by linarith
      rw [aux,max_self]
    have g := (ih (by omega)).append (Walk.edge low i j)
    rw [gap,add_zero] at g
    exact g

theorem wide (hn : 2 ≤ n) :
    Sharp (low (n := n)) line ∧ ExactWidth (low (n := n)) line 1 ∧
    radius (low (n := n)) line = ((n:ℝ)-1)/n := by
  let x : Fin n := ⟨0,by omega⟩
  let y : Fin n := ⟨n-1,by omega⟩
  have two : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : 1 ≤ n := by omega
  have d : line x y = (n:ℝ)-1 := by
    rw [line_eq (show x ≤ y from Nat.zero_le _)]
    change ((n-1:ℕ):ℝ) - (0:ℕ) = (n:ℝ) - 1
    rw [Nat.cast_sub hn',Nat.cast_one,Nat.cast_zero,sub_zero]
  have w : ExactWidth (low (n := n)) line 1 := by
    refine ⟨⟨zero_le_one,fun i j => sub_le_iff_le_add.mp (le_max_right _ _)⟩,x,y,?_⟩
    rw [low,max_eq_right (by linarith only [d,two] : 0 ≤ line x y - 1)]
    exact (sub_add_cancel _ _).symm
  have B := sharp n
  refine ⟨B,w,le_antisymm ?_ ?_⟩
  · simpa only [Fintype.card_fin,mul_one] using
      (B.width_bounds w (by rwa [Fintype.card_fin])).2
  have g : Walk low x y (n-1) 0 := zero_path _ (by omega)
  have path := (w.toWidth.optimal B).path g
  rw [d,Nat.cast_sub hn',Nat.cast_one,sub_add_cancel,zero_add,mul_comm] at path
  exact (div_le_iff₀ (by linarith only [two] : 0 < (n:ℝ))).mpr path

end Example

/-- Both universal constants are attained, even with exact width one. -/
theorem sharp_width (n : ℕ) (hn : 2 ≤ n) :
    (∃ L U : Table (Fin n), Sharp L U ∧ ExactWidth L U 1 ∧ radius L U = 1/2) ∧
    (∃ L U : Table (Fin n), Sharp L U ∧ ExactWidth L U 1 ∧ radius L U = ((n:ℝ)-1)/n) :=
  ⟨⟨_,_,Example.flat hn⟩,⟨_,_,Example.wide hn⟩⟩

end
end CompletionSets.Center
