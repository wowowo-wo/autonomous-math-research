import RobustWeights.Weights

/-! # Adding labels around old centers -/


namespace RobustWeights
noncomputable section
open Finset Equiv

open scoped Classical
variable {X Y : Type*} {d : X → X → ℝ} {e : Y → Y → ℝ}
    {a B C T U h t : ℝ} {f : Y → X} {r : X → Y} {y : Y}

structure Expansion (d : X → X → ℝ) (e : Y → Y → ℝ) (f : Y → X)
    (r : X → Y) (y : Y) (a h : ℝ) : Prop where
  big : Metric d
  old : Metric e
  keep : ∀ i, r (f i) = i
  iso : ∀ i j, d (f i) (f j) = e i j
  close : ∀ x, d x (f (r x)) ≤ h
  far : ∀ x, x ≠ f (r x) → a ≤ e y (r x)

namespace Expansion
variable (b : Expansion d e f r y a h)
include b

theorem nn : 0 ≤ h := (b.big.nn _ _).trans (b.close (f y))

theorem old_link (i j : Y) (l : Link e t i j) : Link d t (f i) (f j) :=
  l.map fun _ _ g => by rwa [b.iso]

theorem project (i j : X) : |d i j - e (r i) (r j)| ≤ 2*h := by
  rw [← b.iso, abs_le]
  have m := b.big
  constructor
  · linarith [m.tri (f (r i)) i (f (r j)),m.tri i j (f (r j)),
      m.symm (f (r i)) i,b.close i,b.close j]
  · linarith [m.tri i (f (r i)) j,m.tri (f (r i)) (f (r j)) j,
      m.symm (f (r j)) j,b.close i,b.close j]

theorem ends (s : Stop d a U) (v : Stop e a T) : U ≤ T ∧ T ≤ U+2*h := by
  have q := v.move s f (h := 0) (by intro i j; simp [b.iso])
  exact ⟨by simpa using q,s.move v r b.project⟩

theorem only_old (s : Stop d a U) (ht : h ≤ t) (lt : t < U) (z : X)
    (l : Link d t (f y) z) : z = f (r z) := by
  by_contra ne
  have q := s.2 t lt _ _ (l.trans (Link.edge ((b.close z).trans ht)))
  rw [b.iso] at q
  linarith [b.far z ne,b.nn]

theorem clean_link
    (old : ∀ z, Link d t (f y) z → z = f (r z)) (z : X)
    (l : Link d t (f y) z) : Link e t y (r z) := by
  intro S hy hz
  obtain ⟨u,⟨lu,hu⟩,v,hv,w⟩ := l {x | Link d t (f y) x ∧ r x ∈ S}
    ⟨Link.self _ _ _,by rwa [b.keep]⟩ (fun g => hz g.2)
  have lv := lu.trans (Link.edge w)
  refine ⟨r u,hu,r v,fun g => hv ⟨lv,g⟩,?_⟩
  rwa [← b.iso, ← old u lu, ← old v lv]

theorem clean [Fintype X] [Fintype Y]
    (old : ∀ z, Link d t (f y) z → z = f (r z)) :
    part d (f y) t = part e y t := by
  have eq : block d t (f y) = (block e t y).image f := by
    ext z
    rw [mem_block,mem_image]
    exact ⟨fun l => ⟨r z,mem_block.mpr (b.clean_link old z l),(old z l).symm⟩,
      by rintro ⟨i,hi,rfl⟩; exact b.old_link _ _ (mem_block.mp hi)⟩
  unfold part
  rw [eq,card_image_of_injective _ (Function.LeftInverse.injective b.keep)]

theorem unchanged [Fintype X] [Fintype Y] (s : Stop d a U) (ht : h ≤ t) (lt : t < U) :
    part d (f y) t = part e y t := b.clean (b.only_old s ht lt)

theorem counts [Fintype X] [Fintype Y] (ht : h ≤ t) : mass d t ≤ mass e t := by
  refine mass_le_reflect b.big b.old (f := r) ?_
  intro i j l
  have edge (z : X) : Link d t z (f (r z)) := Link.edge ((b.close z).trans ht)
  exact ((edge i).trans (b.old_link _ _ l)).trans ((edge j).symm b.big)
end Expansion

end
end RobustWeights
