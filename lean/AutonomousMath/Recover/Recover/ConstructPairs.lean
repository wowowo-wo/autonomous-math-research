import Recover.ConstructTable
import Mathlib.Tactic.Ring

/-! # A short list of determining pairs -/

namespace Recover.Grid
open Point Body

variable {h f p : ℕ}

/-- The two cross-block tests for a cell use only its chosen index. -/
inductive Probe (h f p : ℕ) where
  | atCenter (y : Label h f p)
  | atRoot (y : Label h f p)
  | atAnchor (b : Fin f) (y : Label h f p)
  | markers (m n : Marker h)
  | incidence (x : Cell h) (t : Fin 2)
  | internal (b : Fin f) (a c : Body p)
  | selectedV (x : Cell h) (b : Fin f)
  | selectedH (x : Cell h) (b : Fin f)
  deriving Fintype

def edge (u : Secret h f p) : Probe h f p → Label h f p × Label h f p
  | .atCenter y => (.inl center, y)
  | .atRoot y => (.inl root, y)
  | .atAnchor b y => (.inr (b, anchor), y)
  | .markers m n => (.inl (marker m), .inl (marker n))
  | .incidence x t => (.inl (cell x), .inl (marker (t, coord x t)))
  | .internal b a c => (.inr (b,a), .inr (b,c))
  | .selectedV x b => (.inl (cell x), .inr (b, vert (u (x,b))))
  | .selectedH x b => (.inl (cell x), .inr (b, horiz (u (x,b))))

def queries (u : Secret h f p) : Finset (Label h f p × Label h f p) :=
  Finset.univ.image (edge u) ∪ Finset.univ.image (fun q => (edge u q).swap)

theorem edge_mem (u : Secret h f p) (q : Probe h f p) : edge u q ∈ queries u :=
  Finset.mem_union.mpr (.inl (Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩))

theorem symmetric (u : Secret h f p) : Symmetric (queries u) := by
  intro x y hm
  rcases Finset.mem_union.mp hm with h | h
  · obtain ⟨q, _, eq⟩ := Finset.mem_image.mp h
    exact Finset.mem_union.mpr (.inr (Finset.mem_image.mpr
      ⟨q, Finset.mem_univ _, congrArg Prod.swap eq⟩))
  · obtain ⟨q, _, eq⟩ := Finset.mem_image.mp h
    exact Finset.mem_union.mpr (.inl (Finset.mem_image.mpr
      ⟨q, Finset.mem_univ _, congrArg Prod.swap eq⟩))

theorem card_probe (h f p : ℕ) :
    Fintype.card (Probe h f p) =
      (f + 2) * Fintype.card (Label h f p) + 6 * (h * h) +
      f * (2 * p + 1) ^ 2 + 2 * (h * h * f) := by
  rw [← Fintype.card_congr (Probe.proxyTypeEquiv h f p)]
  simp [Label, Cell, Marker, card_body]
  ring

theorem card_queries (hp : 1 ≤ p) (u : Secret h f p) :
    (queries u).card ≤ 18 *
      (Fintype.card (Label h f p) * f + f * p ^ 2 + Fintype.card (Label h f p)) := by
  have h1 : (queries u).card ≤ Fintype.card (Probe h f p) + Fintype.card (Probe h f p) := by
    unfold queries
    apply (Finset.card_union_le _ _).trans
    rw [← Finset.card_univ]
    exact Nat.add_le_add Finset.card_image_le Finset.card_image_le
  rw [card_probe] at h1
  have hh : h * h ≤ Fintype.card (Label h f p) := by rw [card_label]; omega
  have hhf := Nat.mul_le_mul_right f hh
  have hpf := Nat.mul_le_mul_left f
    (Nat.pow_le_pow_left (show 2 * p + 1 ≤ 3 * p by omega) 2)
  rw [Nat.mul_pow, show f * (3 ^ 2 * p ^ 2) = 9 * (f * p ^ 2) by ring] at hpf
  rw [Nat.add_mul, Nat.mul_comm f] at h1
  omega

end Recover.Grid
