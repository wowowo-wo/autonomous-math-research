import RobustWeights.Basic

/-! # Component inclusions and uniform shares -/


namespace RobustWeights
noncomputable section
open Finset Equiv

open scoped Classical
variable {X Y : Type*} {d : X → X → ℝ} {x y z : X} {t u : ℝ}

theorem Link.self (d : X → X → ℝ) (t : ℝ) (x : X) : Link d t x x :=
  fun _ h g => False.elim (g h)

theorem Link.edge (h : d x y ≤ t) : Link d t x y := fun _ f g => ⟨x,f,y,g,h⟩

theorem Link.trans (h : Link d t x y) (g : Link d t y z) : Link d t x z := by
  intro S hx hz
  by_cases p : y ∈ S
  · exact g S p hz
  exact h S hx p

theorem Link.symm (h : Link d t x y) (m : Metric d) : Link d t y x := by
  intro S hy hx
  obtain ⟨a,ha,b,hb,p⟩ := h Sᶜ hx (fun hn => hn hy)
  exact ⟨b,of_not_not hb,a,ha,by rw [m.symm]; exact p⟩

theorem Link.map {f : X → Y} {e : Y → Y → ℝ} (h : Link d t x y)
    (le : ∀ i j, d i j ≤ t → e (f i) (f j) ≤ u) : Link e u (f x) (f y) := by
  intro S hx hy
  obtain ⟨a,ha,b,hb,p⟩ := h (f ⁻¹' S) hx hy
  exact ⟨f a,ha,f b,hb,le a b p⟩

theorem Link.mono (h : Link d t x y) (le : t ≤ u) : Link d u x y :=
  h.map (f := id) fun _ _ p => p.trans le

variable [Fintype X]

theorem mem_block : y ∈ block d t x ↔ Link d t x y := by simp [block]

theorem in_block (d : X → X → ℝ) (t : ℝ) (x : X) : x ∈ block d t x :=
  mem_block.mpr (Link.self _ _ _)

theorem card_pos (d : X → X → ℝ) (t : ℝ) (x : X) : 0 < (block d t x).card :=
  Finset.card_pos.mpr ⟨x,in_block _ _ _⟩

theorem Link.block_eq (h : Link d t x y) (m : Metric d) : block d t x = block d t y := by
  ext z
  exact mem_block.trans ((show Link d t x z ↔ Link d t y z from
    ⟨fun p => (h.symm m).trans p,fun p => h.trans p⟩).trans mem_block.symm)

theorem part_pos (d : X → X → ℝ) (x : X) (t : ℝ) : 0 < part d x t :=
  inv_pos.mpr (Nat.cast_pos.mpr (card_pos _ _ _))

theorem part_bound (d : X → X → ℝ) (x : X) (t : ℝ) : part d x t ≤ 1 :=
  inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (card_pos _ _ _))

theorem decreasing (d : X → X → ℝ) (x : X) : Antitone (part d x) := by
  intro t u h
  have sub : block d t x ⊆ block d u x :=
    fun _ m => mem_block.mpr ((mem_block.mp m).mono h)
  unfold part
  exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (card_pos d t x))
    (Nat.cast_le.mpr (card_le_card sub)) |>.trans_eq (one_div _) |>.trans' (one_div _).symm.le

theorem part_int (d : X → X → ℝ) (x : X) (a b : ℝ) :
    IntervalIntegrable (part d x) MeasureTheory.volume a b :=
  (decreasing d x).intervalIntegrable

theorem mass_int (_m : Metric d) (a b : ℝ) :
    IntervalIntegrable (mass d) MeasureTheory.volume a b :=
  (show Antitone (mass d) from fun _ _ h => sum_le_sum fun x _ => decreasing d x h).intervalIntegrable

end
end RobustWeights
