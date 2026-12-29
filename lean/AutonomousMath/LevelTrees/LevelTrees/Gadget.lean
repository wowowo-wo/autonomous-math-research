import LevelTrees.GadgetNet

/-! # The replacement gadget

The direct route alternates long edges and short pairs. The second
route consists of small links and the pairs selected for the next
round, followed by an extra edge. Buying the second route and the
short pairs on the direct route serves all new demands and connects
the old ports.
-/

namespace LevelTrees
open scoped Classical
noncomputable section

namespace Gadget
variable {a b : ℕ}

def mate (x : Fresh a b) : Fresh a b := (x.1, !x.2)

def selected (a b : ℕ) : Finset (Edge a b) :=
  Finset.univ.image fun i : Fin b => Sum.inl (Sum.inr i, true)

lemma many (a b : ℕ) : (selected a b).card = b := by
  unfold selected
  rw [Finset.card_image_of_injective _ (by intro i j hij; simpa using hij)]
  simp

namespace Prices
variable (q : Prices a b)

def shortPair (i : Fin a) : Vertex a b × Vertex a b × ℝ :=
  (.inl (.inl i, false), .inl (.inl i, true), q.D)

def link (i : Fin b) : Vertex a b × Vertex a b × ℝ :=
  (prev (.inr i), .inl (.inr i, false), q.e)

def bridge : Vertex a b × Vertex a b × ℝ :=
  (afterPairs .inr b le_rfl, R _, q.c)

def rest : List (Vertex a b × Vertex a b × ℝ) :=
  (Finset.univ.toList.map q.shortPair ++ Finset.univ.toList.map q.link) ++ [q.bridge]

theorem valid (p) (hp : p ∈ q.rest) : Paid q.network p := by
  simp only [rest, List.mem_append, List.mem_map, List.mem_singleton] at hp
  rcases hp with (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) | rfl
  · exact Or.inr ⟨.inl (.inl i,true), rfl⟩
  · exact Or.inr ⟨.inl (.inr i,false), rfl⟩
  · exact Or.inl ⟨rfl,rfl,rfl⟩

theorem bill_eq : bill q.rest + (b : ℝ) * q.D = q.H + (a : ℝ) * q.D := by
  simp [bill, rest, Function.comp_def, shortPair, link, bridge, List.map_const',
    List.sum_replicate]
  linarith [q.second]

theorem cover (f : Vertex a b → Bool) (hf : Flat q.network (selected a b) q.rest f) :
    f (L _) = f (R _) ∧ ∀ x, f (.inl x) = f (.inl (mate x)) := by
  have pair (i : Pair a b) : f (.inl (i, false)) = f (.inl (i, true)) := by
    cases i with
    | inl i =>
        apply hf.2 (q.shortPair i)
        exact List.mem_append_left _ (List.mem_append_left _
          (List.mem_map_of_mem (by simp)))
    | inr i =>
        exact hf.1 (.inl (.inr i, true))
          (Finset.mem_image_of_mem (fun j => Sum.inl (Sum.inr j,true)) (Finset.mem_univ i))
  have entry (i : Fin b) : f (prev (.inr i)) = f (.inl (.inr i,false)) := by
    apply hf.2 (q.link i)
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_map_of_mem (by simp)))
  constructor
  · have walk := follow Sum.inr f (fun i => (entry i).trans (pair (.inr i))) b le_rfl
    exact walk.trans (hf.2 q.bridge (by simp [rest]))
  · rintro ⟨i,(_|_)⟩
    · exact pair i
    · exact (pair i).symm

def build : Device (Fresh a b) (Edge a b) q.H q.D b (a + 1) where
  N := q.network
  mate := mate
  rev := by rintro ⟨i,(_|_)⟩ <;> rfl
  linked := by
    rintro ⟨i,(_|_)⟩
    · exact ⟨.inl (i,true), rfl, Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨.inl (i,true), rfl, Or.inr ⟨rfl,rfl⟩⟩
  act := selected a b
  many := many a b
  active := by
    intro e he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    exact ⟨rfl, (.inr i,false), rfl,rfl⟩
  side := by
    intro e he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    rfl
  small := q.small
  length := q.length
  height := q.height
  rest := q.rest
  valid := q.valid
  bound := by
    rw [q.bill_eq, Nat.cast_add, Nat.cast_one]
    linarith [q.hD]
  cover := q.cover

end Prices
end Gadget

open Gadget

/-- One step replaces a demand by h² active pairs and h−1 other pairs.
The bridge has a spare unit of length even for h = 4 and D = 1. -/
theorem device (h : ℕ) (hh : 4 ≤ h) (D : ℝ) (hD : 1 ≤ D) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E),
      Fintype.card V = 2*(h^2+h-1) ∧
      Nonempty (Device V E (((h:ℝ)^2+2*h-1)*D) D (h^2) h) := by
  have hr : (4:ℝ) ≤ h := by exact_mod_cast hh
  have hpos : 0 < D := by linarith
  have hb : 1 ≤ (h : ℝ)^2 := by nlinarith
  have he : D / (h : ℝ)^2 ≤ D := div_le_self hpos.le hb
  have sg : ((h : ℝ)+1)*D + 1 ≤ (2*(h:ℝ)-2)*D := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) hpos.le]
  have sD : D + 1 ≤ (2*(h:ℝ)-2)*D := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) hpos.le]
  let q : Prices (h-1) (h^2) := {
    D := D
    g := ((h:ℝ)+1)*D
    e := D / (h:ℝ)^2
    c := (2*(h:ℝ)-2)*D
    H := ((h:ℝ)^2+2*h-1)*D
    hD := hpos
    hg := mul_pos (by linarith) hpos
    he := div_pos hpos (by linarith)
    sD := sD
    sg := sg
    se := by linarith
    direct := by
      rw [Nat.cast_sub (by omega : 1 ≤ h), Nat.cast_one]
      ring
    second := by
      rw [Nat.cast_pow, mul_add, mul_div_cancel₀ _ (by linarith : (h:ℝ)^2 ≠ 0)]
      ring }
  refine ⟨Fresh (h-1) (h^2), Edge (h-1) (h^2), inferInstance, inferInstance, ?_, ?_⟩
  · simp only [Fresh, Pair, Fintype.card_prod, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_bool]
    omega
  · have built := q.build
    rw [Nat.sub_add_cancel (by omega : 1 ≤ h)] at built
    exact ⟨built⟩

end
end LevelTrees
