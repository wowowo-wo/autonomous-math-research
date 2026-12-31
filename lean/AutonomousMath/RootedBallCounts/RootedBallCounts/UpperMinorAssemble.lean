import RootedBallCounts.UpperMinorTypes

/-! An occurrence matching of full components determines their union. -/
namespace RootedBallCounts.Pieces
open Finset SimpleGraph
noncomputable section
open scoped Classical
variable {V I J : Type*} {G F : SimpleGraph V}

theorem join_isos (p : V → I) (q : V → J) (e : I ≃ J)
    (gp : ∀ x y, G.Adj x y → p x = p y)
    (fq : ∀ x y, F.Adj x y → q x = q y)
    (iso : ∀ i, G.induce (fiber p i) ≃g F.induce (fiber q (e i))) :
    Nonempty (G ≃g F) := by
  let f (x : V) := (iso (p x) ⟨x,rfl⟩).val
  have label (x : V) : q (f x) = e (p x) := (iso (p x) ⟨x,rfl⟩).property
  have atLabel (x : V) (i : I) (h : p x = i) :
      f x = (iso i ⟨x,h⟩).val := by subst i; rfl
  have inj : Function.Injective f := by
    intro x y eq
    have lab : p x = p y := e.injective ((label x).symm.trans
      ((congrArg q eq).trans (label y)))
    rw [atLabel x (p y) lab,atLabel y (p y) rfl] at eq
    exact congrArg Subtype.val ((iso _).injective (Subtype.ext eq))
  have surj : Function.Surjective f := by
    intro y
    obtain ⟨i,hi⟩ := e.surjective (q y)
    obtain ⟨x,hx⟩ := (iso i).surjective ⟨y,hi.symm⟩
    exact ⟨x.val,(atLabel _ i x.property).trans (congrArg Subtype.val hx)⟩
  refine ⟨⟨Equiv.ofBijective f ⟨inj,surj⟩,fun {x y} => ?_⟩⟩
  change F.Adj (f x) (f y) ↔ G.Adj x y
  by_cases h : p x = p y
  · rw [atLabel x _ h,atLabel y _ rfl]
    exact (iso (p y)).map_adj_iff
  · exact iff_of_false (fun adj => h (e.injective
      ((label x).symm.trans ((fq _ _ adj).trans (label y))))) (fun adj => h (gp _ _ adj))

variable [Fintype V]

theorem assemble (p : V → I) (q : V → J) (s : V ≃ V)
    (gp : ∀ x y, G.Adj x y → p x = p y)
    (fq : ∀ x y, F.Adj x y → q x = q y)
    (same : ∀ x, Nonempty (G.induce (fiber p (p x)) ≃g F.induce (fiber q (q (s x))))) :
    Nonempty (G ≃g F) := by
  let P : V → Set.range p := fun x => ⟨p x,x,rfl⟩
  let Q : V → Set.range q := fun x => ⟨q x,x,rfl⟩
  have op : Function.Surjective P := by
    rintro ⟨y,x,rfl⟩
    exact ⟨x,rfl⟩
  have oq : Function.Surjective Q := by
    rintro ⟨y,x,rfl⟩
    exact ⟨x,rfl⟩
  let _ := Fintype.ofSurjective P op
  let _ := Fintype.ofSurjective Q oq
  have h (x : V) : token G P (P x) = token F Q (Q (s x)) := by
    apply token_eq.mpr
    have he (x : V) : fiber P (P x) = fiber p (p x) :=
      Set.ext (fun _ => ⟨fun eq => congrArg Subtype.val eq,fun eq => Subtype.ext eq⟩)
    have hf (x : V) : fiber Q (Q x) = fiber q (q x) :=
      Set.ext (fun _ => ⟨fun eq => congrArg Subtype.val eq,fun eq => Subtype.ext eq⟩)
    rw [he,hf]
    exact same x
  obtain ⟨e,he⟩ := match_labels P Q op oq s h
  exact join_isos P Q e (fun x y adj => Subtype.ext (gp x y adj))
    (fun x y adj => Subtype.ext (fq x y adj)) (fun i => (token_eq.mp (he i)).some)

end
end RootedBallCounts.Pieces
