import LevelTrees.GadgetArms

/-! # Lengths and a Lipschitz witness for the two routes -/

namespace LevelTrees.Gadget
open scoped Classical
noncomputable section

/-- Matched pairs cost D. Each direct pair has an incoming edge of length g.
Each second-arm pair has an incoming edge of length e. The last edges of
the two routes have lengths g and c respectively. -/
structure Prices (a b : ℕ) where
  D : ℝ
  g : ℝ
  e : ℝ
  c : ℝ
  H : ℝ
  hD : 0 < D
  hg : 0 < g
  he : 0 < e
  sD : D + 1 ≤ c
  sg : g + 1 ≤ c
  se : e + 1 ≤ c
  direct : (a : ℝ) * (g + D) + g = H
  second : (b : ℝ) * (e + D) + c = H

namespace Prices
variable {a b : ℕ} (q : Prices a b)

theorem hc : 1 ≤ q.c := by linarith [q.hD, q.sD]

theorem margin (i : Edge a b) : weight q.D q.g q.e i + 1 ≤ q.c := by
  rcases i with ⟨(i|i),(_|_)⟩|⟨⟩ <;> first | exact q.sD | exact q.sg | exact q.se

def network : Net (Vertex a b) (Edge a b) where
  l := left
  r := right
  w := weight q.D q.g q.e
  c := cut
  extra x y z := x = afterPairs .inr b le_rfl ∧ y = R _ ∧ z = q.c
  pos := by
    rintro (⟨(i|i),(_|_)⟩|⟨⟩) <;> first | exact q.hD | exact q.hg | exact q.he
  basis := basis
  span := span
  strict := by
    rintro _ _ _ ⟨_, _, rfl⟩ i _
    exact q.margin i
  extra_pos := by
    rintro _ _ _ ⟨_, _, rfl⟩
    exact q.hc

theorem small (i : Edge a b) : q.network.w i ≤ q.H := by
  have h : 0 ≤ (b : ℝ) * (q.e + q.D) :=
    mul_nonneg (Nat.cast_nonneg b) (add_pos q.he q.hD).le
  change weight q.D q.g q.e i ≤ _
  linarith [q.margin i, q.second]

/-- Only the direct arm contributes to the distance between the ports
in the tree. -/
theorem length : q.network.full (L _) (R _) = q.H := by
  rw [Net.full, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_sum_type]
  simp [network, cut, weight]
  linarith [q.direct]

/-- A common distance coordinate measured from the left port along
either arm. -/
def level : Vertex a b → ℝ
  | .inr false => 0
  | .inr true => q.H
  | .inl (.inl i, s) => (i.val : ℝ) * (q.g + q.D) + q.g + if s then q.D else 0
  | .inl (.inr i, s) => (i.val : ℝ) * (q.e + q.D) + q.e + if s then q.D else 0

lemma direct_level (k : ℕ) (hk : k ≤ a) :
    q.level (afterPairs .inl k hk) = (k : ℝ) * (q.g + q.D) := by
  cases k <;> simp [afterPairs, L, level]
  ring

lemma second_level (k : ℕ) (hk : k ≤ b) :
    q.level (afterPairs .inr k hk) = (k : ℝ) * (q.e + q.D) := by
  cases k <;> simp [afterPairs, L, level]
  ring

lemma rises (i : Edge a b) :
    q.level (q.network.r i) - q.level (q.network.l i) = q.network.w i := by
  change q.level (right i) - q.level (left i) = weight q.D q.g q.e i
  rcases i with ⟨(i|i),(_|_)⟩|⟨⟩ <;>
    simp only [left, prev, right, q.direct_level, q.second_level] <;>
    simp [level, weight]
  linarith [q.direct]

theorem height : ∃ f, q.network.Lip f ∧ f (L _) = 0 ∧ f (R _) = q.H := by
  refine ⟨q.level, ⟨?_, ?_⟩, rfl, rfl⟩
  · intro i
    rw [abs_sub_comm, q.rises, abs_of_pos (q.network.pos i)]
  · rintro _ _ _ ⟨rfl, rfl, rfl⟩
    rw [q.second_level, abs_sub_comm]
    change |q.H - _| ≤ q.c
    rw [← q.second, add_sub_cancel_left, abs_of_nonneg (by linarith [q.hc] : 0 ≤ q.c)]

end Prices
end
end LevelTrees.Gadget
