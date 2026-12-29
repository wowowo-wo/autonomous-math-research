import RobustWeights.Blocks

/-! # Component counts and individual shares under maps of label sets -/

namespace RobustWeights
open Finset
open scoped Classical

variable {X Y : Type*} {d : X → X → ℝ} {e : Y → Y → ℝ}
    {t u : ℝ} {f : X → Y}

/-- Pulling distances back along a surjection preserves linkage at every
nonnegative threshold, even when several labels have the same image. -/
theorem link_pull (p : Metric e) (sur : Function.Surjective f)
    (dist : ∀ x y, d x y = e (f x) (f y)) (nn : 0 ≤ t) (x y : X) :
    Link d t x y ↔ Link e t (f x) (f y) := by
  constructor
  · intro l
    exact l.map fun i j h => by rwa [← dist]
  obtain ⟨g,hg⟩ := sur.hasRightInverse
  intro l
  have middle : Link d t (g (f x)) (g (f y)) := by
    apply l.map
    intro i j h
    rwa [dist, hg i, hg j]
  have first : Link d t x (g (f x)) := Link.edge (by rw [dist, hg, p.diag]; exact nn)
  have last : Link d t (g (f y)) y := Link.edge (by rw [dist, hg, p.diag]; exact nn)
  exact (first.trans middle).trans last

variable [Fintype X] [Fintype Y]

/-- A map reflecting linkage carries distinct components to distinct ones
on any chosen set of representatives. -/
theorem mass_le_reflect (m : Metric d) (p : Metric e)
    (h : ∀ x y, Link e u (f x) (f y) → Link d t x y) :
    mass d t ≤ mass e u := by
  obtain ⟨s, size, sep⟩ := representatives m t
  have inj : Set.InjOn f (↑s : Set X) := by
    intro x hx y hy eq
    by_contra ne
    exact sep x hx y hy ne (h x y (by rw [eq]; exact Link.self _ _ _))
  rw [← size, ← card_image_iff.mpr inj]
  apply separated p
  intro a ha b hb ne l
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  exact sep x hx y hy (fun eq => ne (congrArg f eq)) (h x y l)

/-- A surjective map preserving linkage cannot increase the component count. -/
theorem mass_le_map (m : Metric d) (p : Metric e) (sur : Function.Surjective f)
    (h : ∀ x y, Link d t x y → Link e u (f x) (f y)) :
    mass e u ≤ mass d t := by
  obtain ⟨g,hg⟩ := sur.hasRightInverse
  apply mass_le_reflect p m (f := g)
  intro x y l
  simpa only [hg x, hg y] using h _ _ l

/-- An injective map preserving linkage sends each component into one
of at least its original size. -/
theorem part_le_map (inj : Function.Injective f)
    (h : ∀ x y, Link d t x y → Link e u (f x) (f y)) (x : X) :
    part e (f x) u ≤ part d x t := by
  have sub : (block d t x).image f ⊆ block e u (f x) := by
    intro b hb
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    exact mem_block.mpr (h _ _ (mem_block.mp hy))
  have size := card_le_card sub
  rw [card_image_of_injective _ inj] at size
  unfold part
  simpa only [one_div] using
    one_div_le_one_div_of_le (Nat.cast_pos.mpr (card_pos d t x) : (0 : ℝ) < _)
      (Nat.cast_le.mpr size)

theorem mass_eq_map (m : Metric d) (p : Metric e) (sur : Function.Surjective f)
    (h : ∀ x y, Link d t x y ↔ Link e u (f x) (f y)) :
    mass d t = mass e u :=
  le_antisymm (mass_le_reflect m p (f := f) fun x y => (h x y).mpr)
    (mass_le_map m p sur fun x y => (h x y).mp)

/-- Component sizes agree when the entire preimage of the target component
maps injectively to that component. -/
theorem part_eq_map (sur : Function.Surjective f)
    (h : ∀ x y, Link d t x y ↔ Link e u (f x) (f y)) (x : X)
    (inj : Set.InjOn f {z | Link e u (f x) (f z)}) :
    part d x t = part e (f x) u := by
  have eq : (block d t x).image f = block e u (f x) := by
    ext b
    constructor
    · intro hb
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
      exact mem_block.mpr ((h x y).mp (mem_block.mp hy))
    · intro hb
      obtain ⟨y,rfl⟩ := sur b
      exact mem_image_of_mem f (mem_block.mpr ((h x y).mpr (mem_block.mp hb)))
  have onBlock : Set.InjOn f (↑(block d t x) : Set X) :=
    inj.mono fun z hz => (h x z).mp (mem_block.mp hz)
  unfold part
  rw [← eq, card_image_iff.mpr onBlock]

end RobustWeights
