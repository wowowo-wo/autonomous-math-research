import RootedBallCounts.UpperMinorDeck
import RootedBallCounts.UpperMinorLabels

/-! Restrict a deck to the union of components having more than R vertices. -/
namespace RootedBallCounts.Pieces
open Finset SimpleGraph
noncomputable section
open scoped Classical
variable {V W : Type*} {G : SimpleGraph V} {F : SimpleGraph W} {R : ℕ}

def ballIso (e : G ≃g F) (x : V) (R : ℕ) :
    G.induce (sphereBall G x R) ≃g F.induce (sphereBall F (e x) R) := by
  have equiv (y : V) : y ∈ sphereBall G x R ↔ e y ∈ sphereBall F (e x) R := by
    change (G.Reachable x y ∧ G.dist x y ≤ R) ↔ (F.Reachable _ _ ∧ F.dist _ _ ≤ R)
    rw [e.dist_eq,Iso.reachable_iff]
  let f : sphereBall G x R → sphereBall F (e x) R :=
    fun y => ⟨e y.val,(equiv y.val).mp y.property⟩
  have inj : Function.Injective f :=
    fun _ _ eq => Subtype.ext (e.injective (congrArg (fun y : sphereBall F (e x) R => y.val) eq))
  have surj : Function.Surjective f := by
    rintro ⟨y,hy⟩
    obtain ⟨v,rfl⟩ := e.surjective y
    exact ⟨⟨v,(equiv v).mpr hy⟩,rfl⟩
  exact ⟨Equiv.ofBijective f ⟨inj,surj⟩,fun {_ _} => e.map_adj_iff⟩

variable [Fintype V]

abbrev core (G : SimpleGraph V) (R : ℕ) := G.induce (large G R)

theorem inside_core (x y : large G R) :
    y ∈ sphereBall (core G R) x R ↔ y.val ∈ sphereBall G x.val R := by
  constructor
  · intro h
    let f : core G R →g G := ⟨Subtype.val,fun {_ _} a => a⟩
    exact ⟨h.1.map f,(f.dist_le h.1).trans h.2⟩
  · intro h
    obtain ⟨p,hp⟩ := h.1.exists_walk_length_eq_dist
    have stays (z : V) (hz : z ∈ p.support) : z ∈ large G R :=
      (large_iff (Walk.reachable_of_mem_support p.start_mem_support hz)).mp x.property
    exact ⟨(p.induce (large G R) stays).reachable,
      (dist_le (p.induce (large G R) stays)).trans
        ((Walk.length_induce _).le.trans (hp.le.trans h.2))⟩

def coreBall (x : large G R) :
    (core G R).induce (sphereBall (core G R) x R) ≃g G.induce (sphereBall G x.val R) := by
  let f : sphereBall (core G R) x R → sphereBall G x.val R :=
    fun y => ⟨y.val.val,(inside_core x y.val).mp y.property⟩
  have inj : Function.Injective f :=
    fun _ _ eq => Subtype.ext (Subtype.ext (congrArg (fun y : sphereBall G x.val R => y.val) eq))
  have surj : Function.Surjective f := by
    rintro ⟨y,hy⟩
    let z : large G R := ⟨y,(large_iff hy.1).mp x.property⟩
    exact ⟨⟨z,(inside_core x z).mpr hy⟩,rfl⟩
  exact ⟨Equiv.ofBijective f ⟨inj,surj⟩,fun {_ _} => Iff.rfl⟩

/-- A common vertex type for the surviving graphs, obtained by matching the
observed positions. The observation isomorphisms need not preserve roots. -/
structure Deck (G F : SimpleGraph V) (R : ℕ) where
  s : V ≃ V
  same : ∀ x, Nonempty (G.induce (sphereBall G x R) ≃g F.induce (sphereBall F (s x) R))

namespace Deck
variable {F : SimpleGraph V} (t : Deck G F R)

theorem agrees (x : V) : x ∈ large G R ↔ t.s x ∈ large F R := by
  rw [large_ball,large_ball,Fintype.card_congr (t.same x).some.toEquiv]

def renumber : large G R ≃ large F R where
  toFun x := ⟨t.s x.val,(t.agrees _).mp x.property⟩
  invFun y := ⟨t.s.symm y.val,(t.agrees _).mpr (by rw [t.s.apply_symm_apply]; exact y.property)⟩
  left_inv x := Subtype.ext (t.s.symm_apply_apply _)
  right_inv y := Subtype.ext (t.s.apply_symm_apply _)

def reduced : SimpleGraph (large G R) := (core F R).comap t.renumber

def lift : t.reduced ≃g core F R := SimpleGraph.Iso.comap t.renumber _

theorem allowed : Allowed t.reduced R (fun _ : large G R => core G R)
    (fun x => sphereBall (core G R) x R) := by
  intro x
  exact ⟨x,⟨(ballIso t.lift x R).trans ((coreBall (t.renumber x)).trans
    ((t.same x.val).some.symm.trans (coreBall x).symm))⟩⟩

theorem big : substantial t.reduced R := by
  intro x
  have h := (large_ball x.val).mp x.property
  have e := (ballIso t.lift x R).trans ((coreBall (t.renumber x)).trans (t.same x.val).some.symm)
  rw [← Fintype.card_congr e.toEquiv] at h
  rw [← Fintype.card_subtype]
  exact h.le.trans (Fintype.card_le_of_injective
    (fun y : sphereBall t.reduced x R => (⟨y.val,y.property.1⟩ :
      {z // t.reduced.Reachable x z}))
    (fun _ _ eq => Subtype.ext (congrArg (fun y : {z // t.reduced.Reachable x z} => y.val) eq)))

end Deck
end
end RootedBallCounts.Pieces
