import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Card

/-! Deleting a prefix and a suffix to obtain a common consecutive word. -/
namespace DimensionGrowth

universe u

variable {A : Type u} {n : ℕ}

abbrev Word (A : Type u) (n : ℕ) := Fin n → A

/-- Two words have a common substring of length at least n-k. -/
def Near (x y : Word A n) (k : ℕ) : Prop :=
  ∃ (i j : ℕ) (_hi : i ≤ k) (_hj : j ≤ k),
    ∀ (t : ℕ) (ht : t+k < n), x ⟨t+i,by omega⟩ = y ⟨t+j,by omega⟩

namespace Near

variable {x y z : Word A n} {k l : ℕ}

theorem refl (x : Word A n) : Near x x 0 :=
  ⟨0,0,le_rfl,le_rfl,fun _ _ => rfl⟩

theorem full (x y : Word A n) : Near x y n := by
  exact ⟨0,0,Nat.zero_le _,Nat.zero_le _,fun t h => by omega⟩

theorem symm (h : Near x y k) : Near y x k := by
  obtain ⟨i,j,hi,hj,h⟩ := h
  exact ⟨j,i,hj,hi,fun t ht => (h t ht).symm⟩

theorem mono (h : Near x y k) (b : k ≤ l) : Near x y l := by
  obtain ⟨i,j,hi,hj,h⟩ := h
  exact ⟨i,j,hi.trans b,hj.trans b,fun t ht => h t (by omega)⟩

theorem trans (h : Near x y k) (g : Near y z l) : Near x z (k+l) := by
  obtain ⟨i,j,hi,hj,h⟩ := h
  obtain ⟨p,q,hp,hq,g⟩ := g
  refine ⟨i+(p-j),q+(j-p),by omega,by omega,?_⟩
  intro t ht
  have a := h (t+(p-j)) (by omega)
  have b := g (t+(j-p)) (by omega)
  apply Eq.trans _ (Eq.trans a (Eq.trans _ (Eq.trans b _)))
  · apply congrArg x
    apply Fin.ext
    dsimp
    omega
  · apply congrArg y
    apply Fin.ext
    dsimp
    omega
  · apply congrArg z
    apply Fin.ext
    dsimp
    omega

theorem eq (h : Near x y 0) : x = y := by
  obtain ⟨i,j,hi,hj,h⟩ := h
  have : i = 0 := by omega
  subst i
  have : j = 0 := by omega
  subst j
  funext t
  exact h t t.isLt

end Near

open scoped Classical

noncomputable def gap (x y : Word A n) : ℕ :=
  Nat.find (show ∃ k, Near x y k from ⟨n,Near.full _ _⟩)

theorem gap_le {x y : Word A n} {k : ℕ} : gap x y ≤ k ↔ Near x y k := by
  constructor
  · intro h
    exact (Nat.find_spec (show ∃ k, Near x y k from ⟨n,Near.full _ _⟩)).mono h
  · exact fun h => Nat.find_min' _ h

theorem gap_self (x : Word A n) : gap x x = 0 :=
  Nat.eq_zero_of_le_zero (gap_le.mpr (Near.refl x))

theorem gap_symm (x y : Word A n) : gap x y = gap y x :=
  le_antisymm (gap_le.mpr (gap_le.mp le_rfl).symm) (gap_le.mpr (gap_le.mp le_rfl).symm)

theorem gap_triangle (x y z : Word A n) : gap x z ≤ gap x y + gap y z :=
  gap_le.mpr ((gap_le.mp le_rfl).trans (gap_le.mp le_rfl))

/-- The core is the substring after trimming h letters from both ends. -/
def core (h : ℕ) (x : Word A n) : Word A (n - 2*h) :=
  fun t => x ⟨t.val+h,by omega⟩

theorem core_diam (h : ℕ) {x y : Word A n} (hc : core h x = core h y) :
    gap x y ≤ 2*h := by
  refine gap_le.mpr ⟨h,h,by omega,by omega,?_⟩
  intro t ht
  exact congrFun hc ⟨t,by omega⟩

def piece (h : ℕ) (x : Word A n) (s : Fin (2*h+1)) : Word A (n - 2*h) :=
  fun t => x ⟨t.val+s.val,by omega⟩

theorem core_in_ball {h : ℕ} {x y : Word A n} (hc : gap x y ≤ h) :
    core h y ∈ Set.range (piece h x) := by
  obtain ⟨i,j,hi,hj,g⟩ := gap_le.mp hc
  refine ⟨⟨h-j+i,by omega⟩,?_⟩
  funext t
  apply Eq.trans _ (Eq.trans (g (t.val+(h-j)) (by omega)) _)
  · apply congrArg x
    apply Fin.ext
    dsimp
    omega
  · apply congrArg y
    apply Fin.ext
    dsimp
    omega

end DimensionGrowth
