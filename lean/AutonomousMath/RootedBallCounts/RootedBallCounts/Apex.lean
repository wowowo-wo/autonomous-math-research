import RootedBallCounts.Deck

namespace RootedBallCounts
namespace Assembly
open SimpleGraph Graphs
noncomputable section
open scoped Classical

variable {V : Type}

/-- Adjoin one isolate if b is false, one universal vertex if b is true. -/
def extra (b : Bool) (G : SimpleGraph V) : SimpleGraph (Option V) where
  Adj
    | none, none => False
    | none, some _ | some _, none => b
    | some x, some y => G.Adj x y
  symm := by
    constructor
    rintro (_|x) (_|y) h <;> first | exact h | exact G.adj_symm h
  loopless := by
    constructor
    rintro (_|x)
    · exact id
    · exact G.loopless.irrefl x

def aug (G : SimpleGraph V) := extra true (extra false G)

theorem extra_iso {G H : SimpleGraph V} (e : G ≃g H) (b : Bool) :
    ∃ f : extra b G ≃g extra b H, f none = none := by
  refine ⟨⟨e.toEquiv.optionCongr,?_⟩,rfl⟩
  rintro (_|x) (_|y) <;> first | rfl | exact e.map_adj_iff

theorem delete_extra {G H : SimpleGraph V} {b : Bool}
    (e : extra b G ≃g extra b H) (h : e none = none) : Nonempty (G ≃g H) := by
  have some (x : V) : ∃ y, e (Option.some x) = Option.some y := by
    cases a : e (Option.some x) with
    | none => exact False.elim (Option.some_ne_none _ (e.injective (a.trans h.symm)))
    | some y => exact ⟨y,rfl⟩
  choose f hf using some
  have bij : Function.Bijective f := by
    constructor
    · intro x y eq
      apply Option.some.inj
      apply e.injective
      rw [hf,hf,eq]
    · intro y
      obtain ⟨_|x,eq⟩ := e.surjective (Option.some y)
      · rw [h] at eq; contradiction
      · exact ⟨x, Option.some.inj ((hf x).symm.trans eq)⟩
  refine ⟨⟨Equiv.ofBijective f bij,?_⟩⟩
  intro x y
  have hxy := e.map_adj_iff (v := Option.some x) (w := Option.some y)
  rw [hf,hf] at hxy
  exact hxy

theorem swap_isolates (G : SimpleGraph V) (a b : V)
    (ha : ∀ x, ¬ G.Adj a x) (hb : ∀ x, ¬ G.Adj b x) :
    ∃ f : G ≃g G, f a = b := by
  have fixed {x y} (h : G.Adj x y) : Equiv.swap a b x = x := by
    apply Equiv.swap_apply_of_ne_of_ne
    · rintro rfl; exact ha y h
    · rintro rfl; exact hb y h
  refine ⟨⟨Equiv.swap a b,?_⟩,Equiv.swap_apply_left _ _⟩
  intro x y
  constructor
  · intro h
    simpa only [Equiv.swap_apply_self] using
      (show G.Adj (Equiv.swap a b (Equiv.swap a b x)) (Equiv.swap a b (Equiv.swap a b y))
        by rw [fixed h,fixed h.symm]; exact h)
  · intro h
    rw [fixed h,fixed h.symm]
    exact h

theorem cancel {G H : SimpleGraph V} (e : extra false G ≃g extra false H) :
    Nonempty (G ≃g H) := by
  have iso (K : SimpleGraph V) (x) : ¬ (extra false K).Adj none x := by
    cases x <;> simp [extra]
  have moved (x) : ¬ (extra false H).Adj (e none) x := by
    obtain ⟨y,rfl⟩ := e.surjective x
    exact fun h => iso G y (e.map_adj_iff.mp h)
  obtain ⟨f,hf⟩ := swap_isolates _ _ _ moved (iso H)
  exact delete_extra (e.trans f) hf

def Universal (G : SimpleGraph V) (x : V) := ∀ y, x ≠ y → G.Adj x y

theorem universal_iff {W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (x : V) : Universal H (f x) ↔ Universal G x := by
  constructor
  · intro h y ne
    exact f.map_adj_iff.mp (h (f y) (fun e => ne (f.injective e)))
  · intro h y ne
    obtain ⟨z,rfl⟩ := f.surjective y
    exact f.map_adj_iff.mpr (h z (fun e => ne (congrArg f e)))

theorem apex (G : SimpleGraph V) : Universal (aug G) none := by
  rintro (_|x) h
  · contradiction
  · rfl

theorem only_apex [Nonempty V] (G : SimpleGraph V) (x) :
    Universal (aug G) x ↔ x = none := by
  refine ⟨?_,fun e => e.symm ▸ apex G⟩
  intro h
  rcases x with _ | (_|v)
  · rfl
  · have := h (some (some (Classical.arbitrary V))) (by simp)
    simp [aug,extra] at this
  · have := h (some none) (by simp)
    simp [aug,extra] at this

theorem reflect [Nonempty V] {G H : SimpleGraph V} (e : aug G ≃g aug H) :
    Nonempty (G ≃g H) := by
  have h := (only_apex H _).mp ((universal_iff e _).mpr (apex G))
  obtain ⟨f⟩ := delete_extra e h
  exact cancel f

theorem aug_connected (G : SimpleGraph V) : (aug G).Connected := by
  have path (x) : (aug G).Reachable none x := by
    by_cases h : none = x
    · rw [h]
    · exact (apex G x h).reachable
  exact ⟨fun x y => (path x).symm.trans (path y)⟩

theorem aug_diameter (G : SimpleGraph V) (x y) : (aug G).dist x y ≤ 2 := by
  have d (u) : (aug G).dist none u ≤ 1 := by
    by_cases h : none = u
    · rw [h,dist_self]; omega
    · exact le_of_eq (dist_eq_one_iff_adj.mpr (apex G u h))
  have h := (aug_connected G).dist_triangle (u := x) (v := none) (w := y)
  rw [dist_comm (u := x) (v := none)] at h
  exact h.trans (Nat.add_le_add (d _) (d _))

end
end Assembly
end RootedBallCounts
