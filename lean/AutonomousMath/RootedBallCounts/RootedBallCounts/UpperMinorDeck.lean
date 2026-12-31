import RootedBallCounts.UpperMinorAssemble

/-! Remove the components of order at most R using only the deck.
All balls in this file require reachability, including on disconnected graphs. -/
namespace RootedBallCounts.Pieces
open Finset SimpleGraph
noncomputable section
open scoped Classical
variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {R : ℕ}

def comp (G : SimpleGraph V) (x : V) : Set V := {y | G.Reachable x y}

omit [Fintype V] in
theorem comp_eq {x y : V} (h : G.Reachable x y) : comp G x = comp G y :=
  Set.ext (fun _ => ⟨fun a => h.symm.trans a,fun a => h.trans a⟩)

def large (G : SimpleGraph V) (R : ℕ) : Set V :=
  {x | R < Fintype.card (comp G x)}

theorem large_iff {x y : V} (h : G.Reachable x y) : x ∈ large G R ↔ y ∈ large G R := by
  simp only [large, Set.mem_ofPred_eq, comp_eq h]

theorem ball_full (x : V) (h : Fintype.card (sphereBall G x R) ≤ R) :
    sphereBall G x R = comp G x := by
  refine Set.Subset.antisymm (fun _ hy => hy.1) ?_
  intro y hy
  refine ⟨hy,?_⟩
  by_contra! far
  obtain ⟨p,hp⟩ := (show G.Reachable x y from hy).exists_walk_length_eq_dist
  have dist (i : Fin (R+1)) : G.dist x (p.getVert i) = i.val := by
    have t := dist_le (p.take i)
    have d := dist_le (p.drop i)
    rw [Walk.take_length,hp,inf_eq_left.mpr (by omega)] at t
    rw [Walk.drop_length,hp] at d
    have b := (p.drop i).reachable.dist_triangle_right x
    omega
  let f : Fin (R+1) → sphereBall G x R := fun i =>
    ⟨p.getVert i, (p.take i).reachable,(dist i).le.trans (by omega)⟩
  have inj : Function.Injective f := by
    intro i j eq
    have same : p.getVert i = p.getVert j := congrArg Subtype.val eq
    exact Fin.ext ((dist i).symm.trans ((congrArg (G.dist x) same).trans (dist j)))
  have bd := (Fintype.card_le_of_injective f inj).trans h
  rw [Fintype.card_fin] at bd
  omega

theorem large_ball (x : V) : x ∈ large G R ↔ R < Fintype.card (sphereBall G x R) := by
  change R < Fintype.card (comp G x) ↔ _
  constructor
  · intro h
    by_contra! small
    rw [ball_full _ small] at small
    exact h.not_ge small
  · intro h
    exact h.trans_le (Fintype.card_le_of_injective
      (fun y : sphereBall G x R => (⟨y.val,y.property.1⟩ : comp G x))
      (fun _ _ eq => Subtype.ext (congrArg (fun a : comp G x => a.val) eq)))

def label (G : SimpleGraph V) (R : ℕ) (x : V) : Option G.ConnectedComponent :=
  if x ∈ large G R then none else some (G.connectedComponentMk x)

theorem label_edge (R : ℕ) (x y : V) (h : G.Adj x y) : label G R x = label G R y := by
  rw [label,label,large_iff h.reachable,ConnectedComponent.connectedComponentMk_eq_of_adj h]

theorem large_fiber {x : V} (h : x ∈ large G R) :
    fiber (label G R) (label G R x) = large G R := by
  ext y
  simp [fiber,label,h]

theorem small_fiber {x : V} (h : x ∉ large G R) :
    fiber (label G R) (label G R x) = sphereBall G x R := by
  rw [ball_full x (le_of_not_gt (fun gt => h ((large_ball _).mpr gt)))]
  ext y
  change label G R y = label G R x ↔ G.Reachable x y
  by_cases hy : y ∈ large G R
  · simp only [label,ite_eq_left hy,ite_eq_right h]
    exact iff_of_false (by simp) (fun r => h ((large_iff r).mpr hy))
  · simp only [label,ite_eq_right hy,ite_eq_right h,Option.some.injEq]
    exact ⟨fun eq => ConnectedComponent.exact eq.symm,fun r => ConnectedComponent.sound r.symm⟩

/-- Root preservation may be dropped in this particular reduction. -/
theorem restore (s : V ≃ V)
    (same : ∀ x, Nonempty (G.induce (sphereBall G x R) ≃g F.induce (sphereBall F (s x) R)))
    (big : Nonempty (G.induce (large G R) ≃g F.induce (large F R))) :
    Nonempty (G ≃g F) := by
  apply assemble (label G R) (label F R) s (label_edge R) (label_edge R)
  intro x
  have eq : x ∈ large G R ↔ s x ∈ large F R := by
    rw [large_ball,large_ball,Fintype.card_congr (same x).some.toEquiv]
  by_cases h : x ∈ large G R
  · rw [large_fiber h,large_fiber (eq.mp h)]
    exact big
  · rw [small_fiber h,small_fiber (mt eq.mpr h)]
    exact same x

end
end RootedBallCounts.Pieces
