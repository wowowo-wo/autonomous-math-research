import HellyGap.Exceptional

/-! # Combining solutions by majorities of three

A fixed ball is kept at every step. The graph operation below gives the
geometric part of the proof. The covering of the constraint indices by
three smaller lists follows the idea of Kozachinskiy and Podolskii.
-/

namespace HellyGap

variable {V I : Type} {G : SimpleGraph V} {T J b s : ℕ}

/-- Test all triples, allowing arbitrary integer radii. -/
def ThreeBalls (G : SimpleGraph V) (T : ℕ) : Prop :=
  ∀ (x y z : V) (a b c : ℕ), G.dist x y ≤ a+b → G.dist x z ≤ a+c →
    G.dist y z ≤ b+c →
    ∃ p, G.dist x p ≤ a+T ∧ G.dist y p ≤ b+T ∧ G.dist z p ≤ c+T

/-- At least two of the three conditions hold. -/
def Majority (A B C : Prop) : Prop := A ∧ B ∨ B ∧ C ∨ C ∧ A

namespace Majority

private theorem common {A B C D E F : Prop} (h : Majority A B C) (k : Majority D E F) :
    A ∧ D ∨ B ∧ E ∨ C ∧ F := by
  rcases h with ⟨a,b⟩ | ⟨b,c⟩ | ⟨c,a⟩ <;>
    rcases k with ⟨d,e⟩ | ⟨e,f⟩ | ⟨f,d⟩ <;>
    first | exact .inl ⟨a,d⟩ | exact .inr (.inl ⟨b,e⟩) | exact .inr (.inr ⟨c,f⟩)

theorem combine (hg : G.Connected) (tr : ThreeBalls G T) (eq : EqualRadius G J)
    (x : I → V) (r : I → ℕ) (z : V) (b s : ℕ) (lo : ∀ i, b ≤ r i)
    (p q u : V) (hp : G.dist z p ≤ b+s) (hq : G.dist z q ≤ b+s) (hu : G.dist z u ≤ b+s) :
    ∃ y, G.dist z y ≤ b + (s + (2*T+J)) ∧
      ∀ i, Majority (G.dist (x i) p ≤ r i+s) (G.dist (x i) q ≤ r i+s)
          (G.dist (x i) u ≤ r i+s) → G.dist (x i) y ≤ r i + (s + (2*T+J)) := by
  let M := b+s+T
  let near (v : V) := Majority (G.dist p v ≤ M) (G.dist q v ≤ M) (G.dist u v ≤ M)
  have shared {v w j : V} (hv : G.dist j v ≤ M) (hw : G.dist j w ≤ M) :
      G.dist v w ≤ M+M := by
    rw [SimpleGraph.dist_comm] at hv
    exact hg.dist_triangle.trans (Nat.add_le_add hv hw)
  have diam (v w : {v : V // near v}) : G.dist v.val w.val ≤ M+M := by
    rcases common v.property w.property with ⟨a,d⟩ | ⟨a,d⟩ | ⟨a,d⟩ <;> exact shared a d
  obtain ⟨y, hy⟩ := eq (fun v : {v : V // near v} => v.val) M diam
  have hzy : G.dist z y ≤ M+J := by
    apply hy ⟨z, ?_⟩
    rw [SimpleGraph.dist_comm] at hp hq
    exact .inl ⟨hp.trans (Nat.le_add_right _ _), hq.trans (Nat.le_add_right _ _)⟩
  refine ⟨y, hzy.trans (by unfold M; omega), fun i hi => ?_⟩
  have pair (v w : V) (hv : G.dist z v ≤ b+s) (hw : G.dist z w ≤ b+s)
      (a : G.dist (x i) v ≤ r i+s) (d : G.dist (x i) w ≤ r i+s) :
      ∃ f, G.dist (x i) f ≤ r i-b+T ∧ G.dist v f ≤ M ∧ G.dist w f ≤ M := by
    rw [SimpleGraph.dist_comm] at hv
    have := lo i
    exact tr (x i) v w (r i-b) (b+s) (b+s) (by omega) (by omega)
      (hg.dist_triangle.trans (Nat.add_le_add hv hw))
  have found : ∃ f, G.dist (x i) f ≤ r i-b+T ∧ near f := by
    rcases hi with ⟨a,d⟩ | ⟨a,d⟩ | ⟨a,d⟩
    · obtain ⟨f, hf, h⟩ := pair p q hp hq a d
      exact ⟨f, hf, .inl h⟩
    · obtain ⟨f, hf, h⟩ := pair q u hq hu a d
      exact ⟨f, hf, .inr (.inl h)⟩
    · obtain ⟨f, hf, h⟩ := pair u p hu hp a d
      exact ⟨f, hf, .inr (.inr h)⟩
  obtain ⟨f, hf, hn⟩ := found
  have d : G.dist f y ≤ M+J := hy ⟨f, hn⟩
  exact (hg.dist_triangle.trans (Nat.add_le_add hf d)).trans (by have := lo i; unfold M; omega)

/-- `Small` tests at most `m` constraints in addition to the fixed ball at `z`. -/
def Small (G : SimpleGraph V) (x : I → V) (r : I → ℕ) (z : V) (b s m : ℕ) : Prop :=
  ∀ A : Finset I, A.card ≤ m → ∃ p, G.dist z p ≤ b+s ∧ ∀ i ∈ A, G.dist (x i) p ≤ r i+s

variable {x : I → V} {r : I → ℕ} {z : V}

/-- Starting the induction requires at most two constraints plus the fixed ball. -/
theorem small_two (tr : ThreeBalls G T) (x : I → V) (r : I → ℕ) (z : V) (b : ℕ)
    (hz : ∀ i, G.dist z (x i) ≤ b+r i)
    (comp : ∀ i j, G.dist (x i) (x j) ≤ r i+r j) :
    Small G x r z b T 2 := by
  classical
  intro A hA
  by_cases card : A.card = 2
  · obtain ⟨i, j, _, rfl⟩ := Finset.card_eq_two.mp card
    obtain ⟨p, hp, hi, hj⟩ := tr z (x i) (x j) b (r i) (r j) (hz i) (hz j) (comp i j)
    refine ⟨p, hp, fun k hk => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact hi
    · exact hj
  by_cases empty : A.Nonempty
  · obtain ⟨i, hi⟩ := empty
    obtain ⟨p, hp, hx, _⟩ := tr z (x i) (x i) b (r i) (r i) (hz i) (hz i) (comp i i)
    refine ⟨p, hp, fun j hj => ?_⟩
    rw [Finset.card_le_one.mp (by omega : A.card ≤ 1) j hj i hi]
    exact hx
  · exact ⟨z, by simp, fun i hi => (empty ⟨i, hi⟩).elim⟩

/-- Remove two disjoint groups of the same size, then take their union
as the third list. Every index remains in at least two of the three lists. -/
theorem Small.grow (hg : G.Connected) (tr : ThreeBalls G T) (eq : EqualRadius G J)
    (lo : ∀ i, b ≤ r i) {m k : ℕ} (small : Small G x r z b s m) (card : 2*k ≤ 3*m) :
    Small G x r z b (s+(2*T+J)) k := by
  classical
  intro A hA
  obtain ⟨B, hB, sizeB⟩ := Finset.exists_subset_card_eq (by omega : A.card-m ≤ A.card)
  have size := Finset.card_sdiff_of_subset hB
  obtain ⟨C, hC, sizeC⟩ := Finset.exists_subset_card_eq
    (by omega : A.card-m ≤ (A \ B).card)
  have sub : C ⊆ A := hC.trans Finset.sdiff_subset
  have size' := Finset.card_sdiff_of_subset sub
  have bound := Finset.card_union_le B C
  obtain ⟨p, hp, hpi⟩ := small (A \ B) (by omega)
  obtain ⟨q, hq, hqi⟩ := small (A \ C) (by omega)
  obtain ⟨u, hu, hui⟩ := small (B ∪ C) (by omega)
  obtain ⟨y, hy, good⟩ := combine hg tr eq x r z b s lo p q u hp hq hu
  refine ⟨y, hy, fun i hi => good i ?_⟩
  by_cases hb : i ∈ B
  · have hc : i ∉ C := fun hc => (Finset.mem_sdiff.mp (hC hc)).2 hb
    exact .inr (.inl ⟨hqi i (Finset.mem_sdiff.mpr ⟨hi,hc⟩),
      hui i (Finset.mem_union.mpr (.inl hb))⟩)
  have hp' := hpi i (Finset.mem_sdiff.mpr ⟨hi,hb⟩)
  by_cases hc : i ∈ C
  · exact .inr (.inr ⟨hui i (Finset.mem_union.mpr (.inr hc)), hp'⟩)
  exact .inl ⟨hp', hqi i (Finset.mem_sdiff.mpr ⟨hi,hc⟩)⟩

/-- Two majority steps double the number of test constraints. -/
theorem small_dyadic (hg : G.Connected) (tr : ThreeBalls G T) (eq : EqualRadius G J)
    (x : I → V) (r : I → ℕ) (z : V) (b : ℕ) (lo : ∀ i, b ≤ r i)
    (hz : ∀ i, G.dist z (x i) ≤ b+r i)
    (comp : ∀ i j, G.dist (x i) (x j) ≤ r i+r j) (n : ℕ) :
    Small G x r z b (T + 2*n*(2*T+J)) (2*2^n) := by
  induction n with
  | zero => simpa using small_two tr x r z b hz comp
  | succ n ih =>
    have mid := Small.grow hg tr eq lo ih (k := 3 * 2^n) (by omega)
    have high := Small.grow hg tr eq lo mid (k := 2 * 2^(n+1)) (by rw [Nat.pow_succ]; omega)
    rw [Nat.mul_add 2 n 1, Nat.mul_one, Nat.add_mul]
    rw [show 2*(2*T+J) = (2*T+J)+(2*T+J) by omega, ← Nat.add_assoc, ← Nat.add_assoc]
    exact high

end Majority
end HellyGap
