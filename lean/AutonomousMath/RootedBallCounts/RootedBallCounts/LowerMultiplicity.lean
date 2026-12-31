import RootedBallCounts.LowerCover
import RootedBallCounts.LowerSuppress

/-! Counting isomorphism classes of the covers after forgetting all colors.
For a fixed target, record the image of one vertex and the new color at
each directed edge. Propagation along the fixed edges determines the map. -/

namespace RootedBallCounts.Core.Frame
open SimpleGraph
open scoped Classical
variable {A : Type} [Fintype A] {P : Core A} {F : Frame P} {d : F.Index}
variable {m : ℕ}

private theorem cover_injective {f g : Code d m}
    (h : ∀ x c, (cover f).next x c = (cover g).next x c) : f = g := by
  funext i
  apply Equiv.ext
  intro j
  have he := congrArg Prod.snd (h (i.val.val.1,j) i.val.val.2)
  change shift f i.val.val j = shift g i.val.val j at he
  rwa [shift_free,shift_free] at he

omit [Fintype A] in
private theorem next_inj (Q : Core A) (c : Color) {x y : A}
    (e : Q.next x c = Q.next y c) : x = y := by
  have he := congrArg (fun z => Q.next z c) e
  simpa only [Core.back] using he

variable [NeZero m]

abbrev Record (A : Type) (m : ℕ) := (A × Fin m) × (A × Fin m → Color → Color)

def Describes (f : Code d m) (Q : Core (A × Fin m)) (r : Record A m) : Prop :=
  ∃ e : Equiv.Perm (A × Fin m), e (F.root,0) = r.1 ∧
    ∀ x c, e ((cover f).next x c) = Q.next (e x) (r.2 x c)

theorem unique_code {f g : Code d m} {Q : Core (A × Fin m)} {r : Record A m}
    (hf : Describes f Q r) (hg : Describes g Q r) : f = g := by
  obtain ⟨u,hu,eu⟩ := hf
  obtain ⟨v,hv,ev⟩ := hg
  let U (x) := u x = v x
  have along (x y) (c) (hx : (cover f).next x c = y) (hy : (cover g).next x c = y) :
      U x ↔ U y := by
    have hu' := eu x c
    have hv' := ev x c
    rw [hx] at hu'
    rw [hy] at hv'
    unfold U
    rw [hu',hv']
    exact ⟨fun e => by rw [e],next_inj Q _⟩
  have he : u = v := by
    apply Equiv.ext
    intro x
    refine (spread d U ?_ ?_ (F.root,0) x).mp (hu.trans hv.symm)
    · intro a ha i
      exact along _ _ _ (tree_next f a ha i) (tree_next g a ha i)
    · intro i
      exact along _ _ _ (cycle_next f i) (cycle_next g i)
  subst v
  exact cover_injective (fun x c => u.injective ((eu x c).trans (ev x c).symm))

theorem describes_of_iso {f : Code d m} {Q : Core (A × Fin m)}
    (e : (cover f).bare ≃g Q.bare) : ∃ r, Describes f Q r := by
  have match_edge (x) (c) : ∃ b, e ((cover f).next x c) = Q.next (e x) b := by
    apply (e.map_adj_iff).mpr
    exact ⟨c,rfl⟩
  choose l hl using match_edge
  exact ⟨(e (F.root,0),l),e.toEquiv,rfl,hl⟩

def same (d : F.Index) (m : ℕ) : Setoid (Code d m) where
  r f g := Nonempty ((cover f).bare ≃g (cover g).bare)
  iseqv := by
    refine ⟨fun _ => ⟨.refl⟩,?_,?_⟩
    · rintro f g ⟨e⟩
      exact ⟨e.symm⟩
    · rintro f g k ⟨e⟩ ⟨e'⟩
      exact ⟨e.trans e'⟩

/-- K uncolored isomorphism classes of m-sheeted covers. The base has
B vertices and k independent chord permutations, where 4k ≥ B. -/
theorem many (d : F.Index) (m : ℕ) [NeZero m] :
    ∃ (K : ℕ) (codes : Fin K → Code d m),
      (∀ i j, ((cover (codes i)).bare ≃g (cover (codes j)).bare) → i = j) ∧
      m.factorial ^ Fintype.card (F.Other d) ≤
        K * ((Fintype.card A*m) * 27^(Fintype.card A*m)) := by
  let S := same d m
  let T := Quotient S
  let cl := Quotient.mk S
  let pick (q : T) := q.out
  have e (x : Code d m) : Nonempty ((cover (pick (cl x))).bare ≃g (cover x).bare) :=
    Quotient.mk_out (s := S) x
  have recd (x : Code d m) : ∃ r, Describes x (cover (pick (cl x))) r :=
    describes_of_iso (Classical.choice (e x)).symm
  choose r hr using recd
  have inj : Function.Injective (fun x => (cl x, r x)) := by
    intro x y h
    obtain ⟨hx,hy⟩ := Prod.mk.inj h
    have hh := hr x
    rw [hx,hy] at hh
    exact unique_code hh (hr y)
  let _ : Fintype T := Fintype.ofFinite _
  let idx := (Fintype.equivFin T).symm
  refine ⟨Fintype.card T,fun i => pick (idx i),?_,?_⟩
  · intro i j h
    have he : cl (pick (idx i)) = cl (pick (idx j)) := Quotient.sound (s := S) ⟨h⟩
    exact idx.injective (((idx i).out_eq.symm.trans he).trans (idx j).out_eq)
  · have hc := Fintype.card_le_of_injective _ inj
    simpa only [Record,Code,Color,Fintype.card_prod,Fintype.card_fun,Fintype.card_perm,
      Fintype.card_fin, show (3:ℕ)^3 = 27 by decide] using! hc

end RootedBallCounts.Core.Frame
