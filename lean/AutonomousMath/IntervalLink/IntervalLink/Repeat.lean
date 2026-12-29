import IntervalLink.Obstruction
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-! # Repeating a lower bound on consecutive copies -/
namespace IntervalLink
open Finset

theorem Serves.mono {V : Type} [LinearOrder V] {D : V → V → ℝ} {E : Finset (V × V)}
    {p q : ℝ} (hd : Metric D) (h : Serves D E p) (hp : p ≤ q) : Serves D E q := by
  intro x y lt c g
  exact h x y lt c fun a b he ha hb e =>
    g a b he ha hb (e.trans (mul_le_mul_of_nonneg_right hp (hd.nonneg x y)))

namespace Repeat
variable {V : Type} [LinearOrder V] {m n : ℕ} (e : Fin m ≃o V) (hm : 0 < m)
def ix (m : ℕ) (i : Fin n) := i.val / m
def atPoint (e : Fin m ≃o V) (hm : 0 < m) (i : Fin n) : V :=
  e ⟨i.val % m, Nat.mod_lt _ hm⟩
def block (i : Fin (n/m)) (v : V) : Fin n :=
  ⟨(e.symm v).val + m * i.val,by
    have t := Nat.mul_le_mul_left m (show i.val+1 ≤ n/m from i.isLt)
    rw [Nat.mul_succ] at t
    have := t.trans (Nat.mul_div_le n m)
    omega⟩

theorem ix_block (i : Fin (n/m)) (v : V) : ix m (block e i v) = i.val := by
  simp only [block,ix,Nat.add_mul_div_left _ _ (show 0 < m from Nat.pos_of_ne_zero
    (fun h => by have := (e.symm v).isLt; omega)),Nat.div_eq_of_lt (e.symm v).isLt,zero_add]

theorem point_block (i : Fin (n/m)) (v : V) : atPoint e hm (block e i v) = v := by
  unfold atPoint block
  rw [← e.apply_symm_apply v]; simp [Nat.mod_eq_of_lt (e.symm v).isLt]

theorem block_lt (i : Fin (n/m)) {x y : V} (h : x < y) : block e i x < block e i y := by
  exact Nat.add_lt_add_right (show (e.symm x).val < (e.symm y).val from e.symm.strictMono h) _

theorem project {u v : Fin n} (h : u ≤ v) (g : ix m u = ix m v) :
    atPoint e hm u ≤ atPoint e hm v := by
  apply e.monotone
  change u.val % m ≤ v.val % m
  unfold ix at g
  have a := Nat.mod_add_div u.val m
  have b := Nat.mod_add_div v.val m
  rw [g] at a
  omega

theorem project_between {x y : V} {i : Fin (n/m)} {u : Fin n}
    (h : u ∈ Set.Icc (block e i x) (block e i y)) :
    ix m u = i.val ∧ atPoint e hm u ∈ Set.Icc x y := by
  have hi : ix m u = i.val := le_antisymm
    ((Nat.div_le_div_right h.2).trans_eq (ix_block e i y))
    ((ix_block e i x).symm.trans_le (Nat.div_le_div_right h.1))
  refine ⟨hi,?_,?_⟩
  · exact (point_block e hm i x).symm.trans_le
      (project e hm h.1 ((ix_block e i x).trans hi.symm))
  · exact (project e hm h.2 (hi.trans (ix_block e i y).symm)).trans_eq (point_block e hm i y)

variable (D : V → V → ℝ) (C : ℝ)
noncomputable def copied (e : Fin m ≃o V) (hm : 0 < m) (D : V → V → ℝ)
    (C : ℝ) (u v : Fin n) : ℝ :=
  if ix m u = ix m v then D (atPoint e hm u) (atPoint e hm v) else C

theorem copied_metric (hd : Metric D) (hc : 0 < C) (hD : ∀ x y, D x y ≤ C) :
    Metric (copied e hm D C : Fin n → Fin n → ℝ) := by
  constructor
  · intro u v; unfold copied; split
    · exact hd.nonneg _ _
    · exact hc.le
  · intro u; simp [copied, hd.refl]
  · intro u v h
    unfold copied
    split
    · next g =>
      apply hd.pos
      intro a
      have := congrArg Fin.val (e.injective a)
      change u.val % m = v.val % m at this
      unfold ix at g
      have b := Nat.mod_add_div u.val m
      rw [g,this,Nat.mod_add_div] at b
      exact h (Fin.ext b.symm)
    · exact hc
  · intro u v
    by_cases h : ix m u = ix m v
    · simp only [copied,h, ↓reduceIte, hd.symm (atPoint e hm u) (atPoint e hm v)]
    · simp [copied,h,Ne.symm h]
  · intro u v w
    unfold copied
    split_ifs with a b g
    · exact hd.tri _ _ _
    · exact False.elim (g (b.symm.trans a))
    · grind
    · exact (hD _ _).trans (le_add_of_nonneg_right hc.le)
    · grind
    · exact le_add_of_nonneg_left (hd.nonneg _ _)
    · exact le_add_of_nonneg_right (hd.nonneg _ _)
    · exact le_add_of_nonneg_left hc.le

theorem block_point (i : Fin (n/m)) (u : Fin n) (hu : ix m u = i.val) :
    block e i (atPoint e hm u) = u := by
  apply Fin.ext
  simpa [block,atPoint,← hu,ix] using Nat.mod_add_div u.val m

theorem forced_block [Fintype V] (hd : Metric D) {q : ℝ} (hq : 1 ≤ q)
    (i : Fin (n/m)) {x y : V} (h : Forced D q x y) :
    Forced (copied e hm D C) q (block e i x) (block e i y) := by
  obtain ⟨c,ne,hc⟩ := h.wall hd hq
  apply Wall.forced (c := fun u => c (atPoint e hm u)) _ (block_lt e i h.1)
  constructor
  · simpa only [point_block] using ne
  intro u v hu hv g
  obtain ⟨au,pu⟩ := project_between e hm hu
  obtain ⟨av,pv⟩ := project_between e hm hv
  simp only [copied,ix_block,au,av,↓reduceIte,point_block] at g
  rcases hc _ _ pu pv g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|t
  · exact .inl ⟨(block_point e hm i u au).symm, (block_point e hm i v av).symm⟩
  · exact .inr (.inl ⟨(block_point e hm i u au).symm, (block_point e hm i v av).symm⟩)
  · exact .inr (.inr t)

theorem bound [Fintype V] (hd : Metric D) (E : Finset (Fin n × Fin n)) {q : ℝ}
    (hq : 1 ≤ q) (h : Hits (copied e hm D C) E q) (L : ℕ)
    (lb : ∀ F, Hits D F q → m * L ≤ 16 * F.card) (hn : m ≤ n) :
    n * L ≤ 32 * E.card := by
  let f := fun w : Fin n × Fin n => ix m w.1
  have per (b : ℕ) (hb : b ∈ range (n/m)) :
      m * L ≤ 16 * (E.filter (fun w => f w = b)).card := by
    let i : Fin (n/m) := ⟨b,mem_range.mp hb⟩
    let F := E.filter (fun w => f w = b)
    let p := fun w : Fin n × Fin n => (atPoint e hm w.1, atPoint e hm w.2)
    refine le_trans (lb (F.image p) ?_) (Nat.mul_le_mul_left _ card_image_le)
    intro x y xy
    rcases h _ _ (forced_block e hm D C hd hq i xy) with m|m
    · left
      have key : (block e i x,block e i y) ∈ F :=
        mem_filter.mpr ⟨m,ix_block e i x⟩
      simpa only [p,point_block] using mem_image_of_mem p key
    · right
      have key : (block e i y,block e i x) ∈ F :=
        mem_filter.mpr ⟨m,ix_block e i y⟩
      simpa only [p,point_block] using mem_image_of_mem p key
  have t := sum_le_sum per
  rw [sum_const,card_range,smul_eq_mul,← mul_sum,
    sum_card_fiberwise_eq_card_filter E (range (n/m)) f] at t
  have c := t.trans (Nat.mul_le_mul_left _ (card_filter_le _ _))
  have a : n ≤ 2 * (n/m * m) := by
    have b := Nat.mod_add_div n m
    rw [Nat.mul_comm m] at b
    have := Nat.mod_lt n hm
    have e := Nat.le_mul_of_pos_left m (Nat.div_pos hn hm)
    omega
  calc
    _ ≤ 2 * (n/m * (m * L)) := by rw [← mul_assoc (n/m) m L, ← mul_assoc]; exact Nat.mul_le_mul_right _ a
    _ ≤ 2 * (16 * E.card) := Nat.mul_le_mul_left _ c
    _ = _ := by ring

end Repeat
end IntervalLink
