import Rips.Cochain
import Mathlib.Topology.MetricSpace.Basic

namespace Rips.Lower
open Classical
noncomputable section

structure Periods (X K I : Type) [MetricSpace X] [Field K] (r : ℝ) where
  p : I → X → X → K
  add : ∀ i x y z, dist x y ≤ r → dist y z ≤ r → dist x z ≤ r →
    p i x y + p i y z = p i x z
  diag : ∀ i x, p i x x = 0
  loop : I → (X → X → K) →ₗ[K] K
  support : ∀ i f, (∀ x y, dist x y ≤ 1 → f x y = 0) → loop i f = 0
  kills : ∀ i (f : X → K), loop i (fun x y => f y - f x) = 0
  dual : ∀ i j, loop i (p j) = if i = j then 1 else 0

structure Pairing (X K I : Type) [LinearOrder X] [MetricSpace X] [Field K] (q : ℕ) (r : ℝ) where
  co : I → List X → K
  closed : ∀ i l, l.length = q+2 → small r l → delta (co i) l = 0
  test : I → (List X → K) →ₗ[K] K
  support : ∀ i f, (∀ l, l.length = q+1 → small 1 l → l.Pairwise (· < ·) → f l = 0) → test i f = 0
  kills : ∀ i f, test i (delta f) = 0
  dual : ∀ i j, test i (co j) = if i = j then 1 else 0

variable {X K I : Type} [MetricSpace X] [Field K] {r : ℝ} [LinearOrder X]

def orient : (X → X → K) →ₗ[K] (X → X → K) where
  toFun f x y := if x < y then f x y else if y < x then -f y x else 0
  map_add' f g := by
    funext x y
    simp only [Pi.add_apply]
    split_ifs <;> simp [add_comm]
  map_smul' c f := by
    funext x y
    simp only [Pi.smul_apply]
    split_ifs <;> simp

def Periods.oriented (P : Periods X K I r) (i : I) := (P.loop i).comp orient

theorem Periods.ordered_support (P : Periods X K I r) (i : I) (f : X → X → K)
    (h : ∀ x y, dist x y ≤ 1 → x < y → f x y = 0) : P.oriented i f = 0 := by
  apply P.support
  intro x y hxy
  change (if x < y then f x y else if y < x then -f y x else 0) = 0
  split_ifs with a b
  · exact h x y hxy a
  · rw [h y x (by rwa [dist_comm]) b,neg_zero]
  rfl

theorem Periods.ordered_kills (P : Periods X K I r) (i : I) (f : X → K) :
    P.oriented i (fun x y => f y - f x) = 0 := by
  unfold oriented
  rw [LinearMap.comp_apply,← P.kills i f]
  apply congrArg
  funext x y
  change (if x < y then f y - f x else if y < x then -(f x - f y) else 0) = _
  split_ifs with a b
  · rfl
  · simp
  · simp [le_antisymm (le_of_not_gt a) (le_of_not_gt b)]

theorem Periods.ordered_dual (P : Periods X K I r) (hr : 1 ≤ r) (i j : I) :
    P.oriented i (P.p j) = if i = j then 1 else 0 := by
  unfold oriented
  rw [LinearMap.comp_apply,← P.dual i j,← sub_eq_zero,← map_sub]
  apply P.support
  intro x y h
  apply sub_eq_zero.mpr
  change (if x < y then P.p j x y else if y < x then -P.p j y x else 0) = _
  split_ifs with a b
  · rfl
  · have e := P.add j x y x (h.trans hr) (by rw [dist_comm]; exact h.trans hr)
      (by rw [dist_self]; exact zero_le_one.trans hr)
    rw [P.diag] at e
    exact (eq_neg_of_add_eq_zero_left e).symm
  simp [le_antisymm (le_of_not_gt a) (le_of_not_gt b),P.diag]

def Periods.base (P : Periods X K I r) (hr : 1 ≤ r) : Pairing X K I 1 r where
  co i l := match l with
    | x::y::_ => P.p i x y
    | _ => 0
  closed i l hl h := by
    match l with
    | [x,y,z] =>
      have a := P.add i x y z (h x (by simp) y (by simp))
        (h y (by simp) z (by simp)) (h x (by simp) z (by simp))
      simp only [delta,sub_zero]
      rw [← a,add_sub_cancel_left,sub_self]
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at hl
  test i := (P.oriented i).comp
    ({ toFun := fun f x y => f [x,y]
       map_add' := by intros; rfl
       map_smul' := by intros; rfl } : (List X → K) →ₗ[K] (X → X → K))
  support i f h := by
    apply P.ordered_support
    intro x y hxy hlt
    apply h [x,y] rfl
    · intro a ha b hb
      simp at ha hb
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
        simp_all [dist_comm]
    · simpa
  kills i f := by
    change P.oriented i (fun x y => delta f [x,y]) = 0
    simp only [delta,sub_zero]
    exact P.ordered_kills i (fun x => f [x])
  dual i j := P.ordered_dual hr i j

end
end Rips.Lower
