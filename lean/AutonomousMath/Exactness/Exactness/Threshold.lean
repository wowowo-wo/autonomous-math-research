import Exactness.Atomize
import Mathlib.Basic.Countable.Basic

namespace Exactness.Threshold
open Classical Finset
noncomputable section

structure X where
  hook : Bool
  idx : ℕ
  deriving DecidableEq

instance : Countable X := Function.Injective.countable
  (f := fun x : X => (x.hook,x.idx)) (by rintro ⟨a,b⟩ ⟨c,d⟩; simp)

def link (x y : X) : Prop :=
  (x.hook = true ∧ (y.hook = true ∨ y.idx ≤ x.idx)) ∨
  (y.hook = true ∧ (x.hook = true ∨ x.idx ≤ y.idx))

def cost (x y : X) : ℝ := if x = y then 0 else if link x y then 1 else 2

instance : MetricSpace X where
  dist := cost
  dist_self x := by simp [cost]
  dist_comm x y := by
    have e : link x y ↔ link y x := or_comm
    simp only [cost,e,eq_comm (a := x)]
  dist_triangle x y z := by
    by_cases a : x = y
    · subst y; simp [cost]
    by_cases b : y = z
    · subst z; simp [cost]
    unfold cost
    rw [ite_eq_right a,ite_eq_right b]
    split_ifs <;> norm_num
  eq_of_dist_eq_zero := by
    intro x y h
    by_contra ne
    unfold cost at h
    rw [ite_eq_right ne] at h
    split at h <;> norm_num at h

theorem near (x y : X) : dist x y ≤ 1 ↔ x = y ∨ link x y := by
  change cost x y ≤ 1 ↔ _
  unfold cost
  split_ifs <;> simp_all

private theorem centers (F : Finset X) :
    ∃ c : X → X, (∀ x ∈ F, c x ∈ F ∧ dist x (c x) ≤ 1) ∧
      ∀ x ∈ F, ∀ y ∈ F, dist x y ≤ 1 → c x = c y := by
  let H := F.filter fun x => x.hook = true
  by_cases h : H.Nonempty
  · obtain ⟨z,hz,high⟩ := H.exists_max_image X.idx h
    obtain ⟨zf,zh⟩ := mem_filter.mp hz
    refine ⟨fun x => if link x z then z else x,?_,?_⟩
    · intro x hx
      dsimp only
      split
      · rename_i e
        exact ⟨zf,(near x z).mpr (Or.inr e)⟩
      · exact ⟨hx,by simp⟩
    have both (x y : X) (hx : x ∈ F) (hy : y ∈ F) (e : link x y) : link x z := by
      refine Or.inr ⟨zh,?_⟩
      rcases e with e|⟨yh,e|e⟩
      · exact Or.inl e.1
      · exact Or.inl e
      · exact Or.inr (e.trans (high y (mem_filter.mpr ⟨hy,yh⟩)))
    intro x hx y hy e
    rcases (near x y).mp e with rfl|l
    · rfl
    simp [both x y hx hy l,both y x hy hx (Or.symm l)]
  refine ⟨id,fun x hx => ⟨hx,by simp⟩,?_⟩
  intro x hx y hy e
  rcases (near x y).mp e with rfl|l|l
  · rfl
  · exact False.elim (h ⟨x,mem_filter.mpr ⟨hx,l.1⟩⟩)
  · exact False.elim (h ⟨y,mem_filter.mpr ⟨hy,l.1⟩⟩)

def dirac (x : X) : Row X where
  weight y := if y = x then 1 else 0
  pos y := by split <;> norm_num
  total := by simpa using (hasSum_ite_eq x (1:ℝ))

theorem local_rows (F : Finset X) :
    ∃ p : X → Row X, (∀ x ∈ F, ∀ y, y ∉ F ∨ 1 < dist x y → (p x).weight y = 0) ∧
      ∀ x ∈ F, ∀ y ∈ F, dist x y ≤ 1 → Close (p x) (p y) 0 := by
  obtain ⟨c,hc,e⟩ := centers F
  refine ⟨fun x => dirac (c x),?_,?_⟩
  · intro x hx y hy
    apply ite_eq_right
    rintro rfl
    exact hy.elim (fun h => h (hc x hx).1) (hc x hx).2.not_gt
  · intro x hx y hy h J
    simp [e x hx y hy h]

theorem obstruction (S ε : ℝ) (hs : S < 2) (he : ε < 1/2) (p : X → Row X)
    (supp : ∀ x y, S < dist x y → (p x).weight y = 0)
    (close : ∀ x y, dist x y ≤ 1 → Close (p x) (p y) ε) : False := by
  let o : X := ⟨true,0⟩
  have lim : Filter.Tendsto (fun J : Finset X => ∑ y ∈ J, (p o).weight y)
      Filter.atTop (nhds 1) := (p o).total
  obtain ⟨J,hJ⟩ := (lim.eventually (lt_mem_nhds (show 2*ε < 1 by linarith))).exists
  let n := J.sup X.idx + 1
  let u : X := ⟨true,n⟩
  let v : X := ⟨false,n⟩
  have a := close o u ((near o u).mpr (Or.inr (Or.inl ⟨rfl,Or.inl rfl⟩))) J
  have b := close u v ((near u v).mpr (Or.inr (Or.inl ⟨rfl,Or.inr le_rfl⟩))) J
  have z : ∑ y ∈ J, (p v).weight y = 0 := by
    apply sum_eq_zero
    intro y hy
    have small : y.idx < n := Nat.lt_succ_of_le (le_sup hy)
    have ne : v ≠ y := fun e => small.ne (congrArg X.idx e.symm)
    have off : ¬link v y := by simp [link,v,small.not_ge]
    apply supp
    change S < cost v y
    rwa [cost,ite_eq_right ne,ite_eq_right off]
  change 2*ε < ∑ y ∈ J, (p o).weight y at hJ
  linarith only [hJ,a,b,z]

end
end Exactness.Threshold
