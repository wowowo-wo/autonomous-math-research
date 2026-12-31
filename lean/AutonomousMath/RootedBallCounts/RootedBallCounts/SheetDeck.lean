import RootedBallCounts.Double

namespace RootedBallCounts
namespace Lifts
open SimpleGraph Graphs
noncomputable section
open scoped Classical

variable {V U : Type} {G : SimpleGraph V} {R : ℕ}

/-- A local isomorphism over a base ball transports every walk of length
at most R from x, including its entire induced radius-R graph. -/
theorem in_ball {E F : SimpleGraph U} (c : E.Connected) (d : F.Connected)
    (conn : G.Connected) (π : U → V) (x : U) (f : U → U)
    (proj : ∀ y z, E.Adj y z → G.dist (π y) (π z) ≤ 1)
    (local_edge : ∀ y z, G.dist (π x) (π y) ≤ R → G.dist (π x) (π z) ≤ R →
      E.Adj y z → F.Adj (f y) (f z)) (y : U) (hy : E.dist x y ≤ R) :
    F.dist (f x) (f y) ≤ E.dist x y ∧ G.dist (π x) (π y) ≤ E.dist x y := by
  generalize eq : E.dist x y = n at *
  induction n generalizing y with
  | zero =>
    rw [c.dist_eq_zero_iff.mp eq,dist_self,dist_self]
    exact ⟨le_rfl,le_rfl⟩
  | succ n ih =>
    obtain ⟨z,hz,l⟩ := geodesic c x y n (show n ≤ E.dist x y by omega)
    change E.dist x z = n at hz
    change E.dist x y = n + E.dist z y at l
    have edge : E.Adj z y := dist_eq_one_iff_adj.mp (by omega)
    obtain ⟨left,right⟩ := ih z hz (by omega)
    have b := conn.dist_triangle.trans (Nat.add_le_add right (proj _ _ edge))
    have a := local_edge z y (by omega) (b.trans hy) edge
    exact ⟨d.dist_triangle.trans (Nat.add_le_add left (dist_eq_one_iff_adj.mpr a).le),b⟩

theorem common_deck [Nonempty U] (conn : G.Connected) (long : LongCycles G R)
    (p : V) (σ τ : Signing G) :
    SameDeck R (double U p σ) (double U p τ) := by
  let E := double U p σ
  let F := double U p τ
  have c : E.Connected := connected conn p σ
  have d : F.Connected := connected conn p τ
  refine ⟨Equiv.refl _,fun x => ?_⟩
  obtain ⟨f,fx,pr,edge⟩ := local_flip conn long p σ τ x
  have forward := in_ball c d conn (proj p) x f (fun _ _ => projected p σ)
    (R := R) (fun y z hy hz => (edge y z hy hz).mpr)
  have rev (y z : Space V U) (hy : G.dist (proj p x) (proj p y) ≤ R)
      (hz : G.dist (proj p x) (proj p z) ≤ R) (a : F.Adj y z) :
      E.Adj (f.symm y) (f.symm z) := by
    have p' (w) : proj p (f.symm w) = proj p w := by simpa using (pr (f.symm w)).symm
    exact (edge _ _ (by rw [p']; exact hy) (by rw [p']; exact hz)).mp (by simpa using a)
  have back := in_ball d c conn (proj p) x f.symm (fun _ _ => projected p τ) rev
  have fs : f.symm x = x := f.symm_apply_eq.mpr fx.symm
  let B := closed E x R
  let D := closed F x R
  have hf (y : B) : f y ∈ D := by
    have h := (forward y y.property).1
    rw [fx] at h
    exact h.trans y.property
  have hb (z : D) : f.symm z ∈ B := by
    have h := (back z z.property).1
    rw [fs] at h
    exact h.trans z.property
  let e : B ≃ D := ⟨fun y => ⟨f y,hf y⟩,fun z => ⟨f.symm z,hb z⟩,
    fun _ => Subtype.ext (f.symm_apply_apply _),fun _ => Subtype.ext (f.apply_symm_apply _)⟩
  refine ⟨⟨e,?_⟩,Subtype.ext fx⟩
  intro y z
  exact edge _ _ ((forward _ y.property).2.trans y.property)
    ((forward _ z.property).2.trans z.property)

end
end Lifts
end RootedBallCounts
