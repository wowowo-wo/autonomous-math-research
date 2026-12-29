import LevelTrees.Lower

/-! # A zero-label extension

The added vertex has no demand. Every choice of its image in the old space
gives a nonexpanding retraction. Projecting a network can only merge old
components, so the sum of their maximum labels cannot increase.
-/

namespace LevelTrees
open Upper Finset
open scoped Classical
noncomputable section

namespace SmallExtension

variable {V : Type} {d t : Table V} {r : V → ℝ}

/-- Give the extra vertex label zero. -/
def label (r : V → ℝ) : Option V → ℝ
  | none => 0
  | some x => r x

variable [Fintype V]

def radius (d : Table V) := 1 + length d univ

def extend (d : Table V) : Table (Option V)
  | none, none => 0
  | some x, some y => d x y
  | _, _ => radius d

private theorem pos (hd : IsMetric d) : 0 < radius d :=
  add_pos_of_pos_of_nonneg zero_lt_one (length_nn hd.upper _)

private theorem bound (hd : IsMetric d) (x y : V) : d x y ≤ radius d :=
  (single_le_sum (f := fun j : V × V => d j.1 j.2)
    (fun _ _ => hd.nn _ _) (mem_univ (x,y))).trans (le_add_of_nonneg_left zero_le_one)

theorem metric (hd : IsMetric d) : IsMetric (extend d) where
  symm x y := by
    cases x <;> cases y <;> first | rfl | exact hd.symm _ _
  diag x := by cases x <;> first | rfl | exact hd.diag _
  nn x y := by
    cases x <;> cases y <;> first | exact le_rfl | exact (pos hd).le | exact hd.nn _ _
  pos := by
    rintro (_|x) (_|y) h
    · exact (h rfl).elim
    · exact pos hd
    · exact pos hd
    exact hd.pos (fun e => h (congrArg some e))
  tri := by
    rintro (_|x) (_|y) (_|z) <;> simp only [extend,add_zero,zero_add]
    · exact le_rfl
    · exact add_nonneg (pos hd).le (pos hd).le
    · exact le_rfl
    · exact le_add_of_nonneg_right (hd.nn _ _)
    · exact le_rfl
    · exact le_add_of_nonneg_left (hd.nn _ _)
    · exact (bound hd _ _).trans (le_add_of_nonneg_right (pos hd).le)
    exact hd.tri _ _ _

theorem level_eq (r : V → ℝ) {a : ℝ} (ha : 0 < a) :
    level (label r) a = (level r a).image some := by
  ext x
  simp only [level,mem_filter,mem_univ,true_and,mem_image]
  cases x <;> simp [label,ha.not_ge]

theorem seen (h : ∀ a, 0 < a → Same d t (level r a)) (a : ℝ) (ha : 0 < a) :
    Same (extend d) (extend t) (level (label r) a) := by
  rw [level_eq _ ha]
  exact (h a ha).map some (Option.some_injective _) (fun _ _ => rfl) (fun _ _ => rfl)

private def back (a : V) (x : Option V) := x.getD a

private theorem back_le (hd : IsMetric d) (a : V) (x y : Option V) :
    d (back a x) (back a y) ≤ extend d x y := by
  cases x <;> cases y
  · exact (hd.diag a).le
  · exact bound hd _ _
  · exact bound hd _ _
  exact le_rfl

theorem lift_length (d : Table V) (E : Edges V) :
    length (extend d) (imageEdges some E) = length d E := by
  have hi := Option.some_injective V
  rw [length,imageEdges,sum_image (hi.prodMap hi).injOn]
  rfl

private theorem project_length (hd : IsMetric d) (a : V) (E : Edges (Option V)) :
    length d (imageEdges (back a) E) ≤ length (extend d) E := by
  induction E using Finset.induction_on with
  | empty => simp [imageEdges,length]
  | @insert e F ne ih =>
    have step := length_insert hd.upper (imageEdges (back a) F) (back a e.1) (back a e.2)
    have goal := step.trans (add_le_add ih (back_le hd a e.1 e.2))
    rw [imageEdges,image_insert,length,length,sum_insert ne,add_comm]
    exact goal

theorem opt_eq [Nonempty V] (hd : IsMetric d) (B : Edges V) :
    opt (extend d) (imageEdges some B) = opt d B := by
  apply le_antisymm
  · obtain ⟨E,hE,eq⟩ := (opt_best d B).1
    have serves : Serves (imageEdges some E) (imageEdges some B) := by
      intro e he
      obtain ⟨p,hp,rfl⟩ := mem_image.mp he
      exact image_join some (hE p hp)
    exact ((opt_best _ _).2 _ serves).trans_eq ((lift_length d E).trans eq)
  obtain ⟨a⟩ := ‹Nonempty V›
  obtain ⟨E,hE,eq⟩ := (opt_best (extend d) (imageEdges some B)).1
  have serves : Serves (imageEdges (back a) E) B := by
    intro e he
    exact image_join (back a) (hE _ (mem_image_of_mem (Prod.map some some) he))
  exact ((opt_best _ _).2 _ serves).trans ((project_length hd a E).trans_eq eq)

private theorem lift_payment (r : V → ℝ) (f : V → V) :
    payment (label r) (Option.map f) = payment r f := by
  have im : univ.image (Option.map f) = insert none ((univ.image f).image some) := by
    ext x
    constructor
    · intro h
      obtain ⟨u,_,rfl⟩ := mem_image.mp h
      cases u with
      | none => exact mem_insert_self _ _
      | some y =>
        exact mem_insert_of_mem (mem_image_of_mem some (mem_image_of_mem f (mem_univ y)))
    intro h
    rcases mem_insert.mp h with rfl|h
    · exact mem_image_of_mem (Option.map f) (mem_univ none)
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    obtain ⟨y,_,rfl⟩ := mem_image.mp hu
    exact mem_image_of_mem (Option.map f) (mem_univ (some y))
  rw [payment,im,sum_insert (by simp),sum_image (Option.some_injective V).injOn]
  change 0 + payment r f = payment r f
  exact zero_add _

private theorem project_payment (a : V) {E : Edges (Option V)}
    {g : Option V → Option V} {f : V → V} (hr : ∀ i, 0 ≤ r i)
    (h : Roots E (label r) g) (b : Roots (imageEdges (back a) E) r f) :
    payment r f ≤ payment (label r) g := by
  let i := fun x : V => g (some x)
  have inj : Set.InjOn i ↑(univ.image f) := by
    intro x hx y hy eq
    have j : Joined E (some x) (some y) := h.eq.mpr eq
    have bp : f x = f y := b.eq.mp (image_join (back a) j)
    exact ((in_group.mp (b.mem hx)).symm.trans bp).trans (in_group.mp (b.mem hy))
  have sub : (univ.image f).image i ⊆ univ.image g := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    exact mem_image_of_mem g (mem_univ (some y))
  have nn (x : Option V) : 0 ≤ label r x := by
    cases x with
    | none => exact le_rfl
    | some y => exact hr y
  unfold payment
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => nn x))
  rw [sum_image inj]
  exact sum_le_sum fun x _ => h.high (some x)

theorem potential_eq [Nonempty V] (hd : IsMetric d) (hr : ∀ i, 0 ≤ r i) :
    potential (extend d) (label r) = potential d r := by
  apply le_antisymm
  · obtain ⟨⟨E,f⟩,h,eq⟩ := (potential_best d r).1
    have lift : Roots (imageEdges some E) (label r) (Option.map f) := by
      refine ⟨?_,?_,?_⟩
      · rintro (_|x)
        · exact Upper.Joined.refl _ _
        exact image_join some (h.own x)
      · intro e he
        obtain ⟨p,hp,rfl⟩ := mem_image.mp he
        exact congrArg some (h.stable p hp)
      rintro (_|x)
      · exact le_rfl
      exact h.high x
    refine ((potential_best _ _).2 (_,_) lift).trans_eq ?_
    change length (extend d) (imageEdges some E) + payment (label r) (Option.map f) = _
    rw [lift_length,lift_payment]
    exact eq
  obtain ⟨a⟩ := ‹Nonempty V›
  obtain ⟨⟨E,g⟩,h,eq⟩ := (potential_best (extend d) (label r)).1
  obtain ⟨f,b⟩ := roots_exist (imageEdges (back a) E) r
  exact ((potential_best _ _).2 (_,_) b).trans
    ((add_le_add (project_length hd a E) (project_payment a hr h b)).trans_eq eq)

end SmallExtension

end
end LevelTrees
