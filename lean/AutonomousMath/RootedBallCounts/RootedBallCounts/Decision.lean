import RootedBallCounts.Apex

namespace RootedBallCounts
namespace Assembly
open SimpleGraph Graphs
noncomputable section
open scoped Classical

variable {V : Type} {R : ℕ}

/-- All nonapex rootings of the first graph and just the apex rooting of
the second graph. The root of entry x is x. -/
def cards (G H : SimpleGraph V) : Option (Option V) → SimpleGraph (Option (Option V))
  | none => aug H
  | some _ => aug G

def Exact (K : V → SimpleGraph V) (R : ℕ) (E : SimpleGraph V) :=
  ∃ σ : V ≃ V, ∀ x, ∃ f : K x ≃g E.induce (closed E (σ x) R), (f x).val = σ x

theorem exact_allows {K : V → SimpleGraph V} {E : SimpleGraph V}
    (h : Exact K R E) : Allowed K id R E := by
  obtain ⟨σ,hσ⟩ := h
  intro y
  obtain ⟨x,rfl⟩ := σ.surjective y
  exact ⟨x,hσ x⟩

theorem full_copy {E : SimpleGraph V} {p : V} (h : ∀ y, E.dist p y ≤ R) :
    ∃ f : E ≃g E.induce (closed E p R), ∀ x, (f x).val = x := by
  let e : V ≃ closed E p R := ⟨fun x => ⟨x,h x⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
  exact ⟨⟨e,fun {_ _} => induce_adj⟩,fun _ => rfl⟩

theorem original [Fintype V] {K E : SimpleGraph V} {p : V}
    (f : K ≃g E.induce (closed E p R)) : ∃ e : K ≃g E, ∀ x, e x = (f x).val := by
  let j := fun x => (f x).val
  have inj : Function.Injective j := fun _ _ h => f.injective (Subtype.ext h)
  let e := Equiv.ofBijective j (Finite.injective_iff_bijective.mp inj)
  exact ⟨⟨e,fun {_ _} => induce_adj.symm.trans f.map_adj_iff⟩,fun _ => rfl⟩

theorem exact_of_iso {G H : SimpleGraph V} (hr : 2 ≤ R) (e : G ≃g H) :
    Exact (cards G H) R (aug G) := by
  obtain ⟨f,_⟩ := extra_iso e.symm false
  obtain ⟨g,hg⟩ := extra_iso f true
  refine ⟨Equiv.refl _,fun x => ?_⟩
  obtain ⟨u,hu⟩ := full_copy (E := aug G) (p := x) (R := R)
    (fun y => (aug_diameter G x y).trans hr)
  cases x with
  | none =>
    refine ⟨g.trans u,?_⟩
    change (u (g none)).val = none
    rw [hg,hu]
  | some y => exact ⟨u,hu _⟩

variable [Fintype V] [Nonempty V] {G H : SimpleGraph V}

theorem reflect_cards {E : SimpleGraph (Option (Option V))}
    (h : Allowed (cards G H) id R E) : Nonempty (G ≃g H) := by
  have at_root (x) : ∃ d, ∃ f : cards G H d ≃g E, f d = x := by
    obtain ⟨d,f,eq⟩ := h x
    obtain ⟨e,he⟩ := original f
    exact ⟨d,e,(he d).trans eq⟩
  obtain ⟨d,e,_⟩ := at_root none
  obtain ⟨x,hx,y,hy⟩ : ∃ x, Universal E x ∧ ∃ y, ¬ Universal E y := by
    refine ⟨e none,(universal_iff e _).mpr ?_,e (some none),?_⟩
    · cases d <;> apply apex
    · rw [universal_iff]
      cases d <;> simp [cards,only_apex]
  obtain ⟨a,g,eg⟩ := at_root x
  obtain ⟨b,f,ef⟩ := at_root y
  have ha : Universal (cards G H a) a := (universal_iff g _).mp (eg.symm ▸ hx)
  have hb : ¬ Universal (cards G H b) b := fun h => hy (ef ▸ (universal_iff f _).mpr h)
  cases a with
  | some u => simp [cards,only_apex] at ha
  | none =>
    cases b with
    | none => exact False.elim (hb (apex _))
    | some v => exact reflect (f.trans g.symm)

/-- The same polynomial-size transformation reduces isomorphism to both
existence questions, already for lists of full-size rooted graphs. -/
theorem isomorphism_reduction (G H : SimpleGraph V) (hr : 2 ≤ R) :
    (Nonempty (G ≃g H) ↔ ∃ E : SimpleGraph (Option (Option V)), E.Connected ∧ Exact (cards G H) R E) ∧
    (Nonempty (G ≃g H) ↔ ∃ E : SimpleGraph (Option (Option V)), E.Connected ∧ Allowed (cards G H) id R E) := by
  have f : Nonempty (G ≃g H) → ∃ E : SimpleGraph (Option (Option V)), E.Connected ∧ Exact (cards G H) R E := by
    rintro ⟨e⟩
    exact ⟨aug G,aug_connected G,exact_of_iso hr e⟩
  constructor
  · exact ⟨f,by rintro ⟨E,_,h⟩; exact reflect_cards (exact_allows h)⟩
  · refine ⟨?_,by rintro ⟨E,_,h⟩; exact reflect_cards h⟩
    intro iso
    obtain ⟨E,c,h⟩ := f iso
    exact ⟨E,c,exact_allows h⟩

end
end Assembly
end RootedBallCounts
