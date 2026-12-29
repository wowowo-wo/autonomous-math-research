import Hierarchy.Region

/-!
# First hit of two common labels

The prefix of a route up to the first common-label hit avoids the other
common label. A surviving connection from this hit to its row owner then
reaches the endpoint while avoiding the other common label.
-/

namespace Hierarchy

open Finset

variable {V : Type*} {G : SimpleGraph V} {N U A : Finset V} {x y z p : V}

/-- A piece cannot contain both endpoints of a pair separated in its ambient set. -/
theorem Piece.excludes_endpoint (hA : Piece G N A) (hxy : ¬ Route G N x y) :
    x ∉ A ∨ y ∉ A := by
  by_cases hx : x ∈ A
  · exact Or.inr fun hy => hxy ((hA.joined x hx y hy).mono hA.sub)
  · exact Or.inl hx

variable [DecidableEq V]

/-- Each hit on one cut has a route to the endpoint avoiding the other cut.
Hence, if neither cut can be avoided along a route to the endpoint, no
route through `U` can exist. -/
private theorem first_hit {B : Finset V}
    (hU : U ⊆ N) (hxp : Route G U x p)
    (hA : ¬ Route G (N \ A) x p) (hB : ¬ Route G (N \ B) x p)
    (viaA : ∀ v ∈ U, v ∈ A → Route G (N \ B) v p)
    (viaB : ∀ v ∈ U, v ∈ B → Route G (N \ A) v p) : False := by
  -- If the next vertex hits a cut, the other prefix can be extended
  -- through this vertex and then along the given route to p.
  have extend (v : V) (hv : v ∈ U)
      (a : v ∈ N \ A → Route G (N \ A) x v)
      (b : v ∈ N \ B → Route G (N \ B) x v) :
      Route G (N \ A) x v ∧ Route G (N \ B) x v := by
    have ha : v ∉ A := fun h =>
      let t := viaA v hv h
      hB ((b t.left).trans t)
    have hb : v ∉ B := fun h =>
      let t := viaB v hv h
      hA ((a t.left).trans t)
    exact ⟨a (mem_sdiff.mpr ⟨hU hv, ha⟩), b (mem_sdiff.mpr ⟨hU hv, hb⟩)⟩
  have hprefix (v : V) (hv : Route G U x v) :
      Route G (N \ A) x v ∧ Route G (N \ B) x v := by
    induction hv with
    | start hx => exact extend _ hx Route.start Route.start
    | step _ e hw ih => exact extend _ hw (ih.1.step e) (ih.2.step e)
  exact hA (hprefix p hxp).1

/-- The contradiction at the end of the four-row argument. The two local
connections already imply that a surviving hit cannot lie in both cuts.
Thus the disjointness of the original components need not be assumed here. -/
theorem hit_contradiction {R Y Z : Finset V} {L : V → Finset V}
    (hY : Y ⊆ N) (hZ : Z ⊆ N)
    (hxp : Route G (N \ R) x p)
    (hxy : ¬ Route G (N \ (L x ∩ L y)) x p)
    (hxz : ¬ Route G (N \ (L x ∩ L z)) x p)
    (hzp : Route G (N \ (L x ∩ L y)) z p)
    (hyp : Route G (N \ (L x ∩ L z)) y p)
    (linkY : ∀ v ∈ N, v ∉ R → v ∈ L y → Route G (Y \ L z) y v)
    (linkZ : ∀ v ∈ N, v ∉ R → v ∈ L z → Route G (Z \ L y) z v) : False := by
  apply first_hit sdiff_subset hxp hxy hxz
  · intro v hv h
    obtain ⟨hvN, hvR⟩ := mem_sdiff.mp hv
    have t := linkY v hvN hvR (mem_inter.mp h).2
    exact (t.symm.mono (sdiff_subset_sdiff hY inter_subset_right)).trans hyp
  · intro v hv h
    obtain ⟨hvN, hvR⟩ := mem_sdiff.mp hv
    have t := linkZ v hvN hvR (mem_inter.mp h).2
    exact (t.symm.mono (sdiff_subset_sdiff hZ inter_subset_right)).trans hzp

end Hierarchy
