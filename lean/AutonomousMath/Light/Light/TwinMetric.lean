import Light.TwinWalk

namespace Light.Twin
open Set
noncomputable section
variable {p : Plan} {x y z : V} {j : ℕ}

@[ext] structure X (p : Plan) where
  val : V
  property : Live p val
def cost (u v : X p) := sInf {r | Walk p u.val v.val r}

variable {u v w : X p} {r : ℝ}

theorem linked (u v : X p) : ∃ t, Walk p u.val v.val t := by
  obtain ⟨_,a⟩ := u.property
  obtain ⟨_,b⟩ := v.property
  exact ⟨_,a.flip.cat b⟩

theorem at_most (h : Walk p u.val v.val r) : cost u v ≤ r :=
  csInf_le ⟨0,fun _ (hr : Walk p _ _ _) => dist_nonneg.trans (hr.bound 0)⟩ h

theorem coord (u v : X p) (k : ℕ) : dist (u.val k) (v.val k) ≤ cost u v :=
  le_csInf (linked u v) fun _ (h : Walk p _ _ _) => h.bound k

theorem rev (u v : X p) : cost u v ≤ cost v u :=
  le_csInf (linked v u) fun _ (h : Walk p _ _ _) => at_most h.flip

theorem tri (u v w : X p) : cost u w ≤ cost u v + cost v w := by
  rw [← sub_le_iff_le_add]
  refine le_csInf (linked u v) ?_
  intro s hs
  rw [sub_le_comm]
  refine le_csInf (linked v w) ?_
  intro t ht
  rw [sub_le_iff_le_add,add_comm]
  exact at_most (Walk.cat hs ht)

instance metric (p : Plan) : MetricSpace (X p) where
  dist := cost
  dist_self u := le_antisymm (at_most (.nil _)) (dist_nonneg.trans (coord u u 0))
  dist_comm u v := le_antisymm (rev u v) (rev v u)
  dist_triangle := tri
  eq_of_dist_eq_zero := by
    intro u v h
    exact X.ext (funext fun k =>
      dist_eq_zero.mp (le_antisymm ((coord u v k).trans h.le) dist_nonneg))

theorem walk_le (h : Walk p u.val v.val r) : dist u v ≤ r := at_most h

open Classical in
def pt (p : Plan) (x : V) : X p :=
  if h : Live p x then ⟨x,h⟩ else ⟨src,0,.nil _⟩

theorem val_pt (h : Live p x) : (pt p x).val = x := by simp [pt,h]

theorem pt_val (u : X p) : pt p u.val = u := X.ext (val_pt u.property)

def edge (p : Plan) (j : ℕ) (a b : X p) := E p j a.val b.val

theorem E.lift (h : E p j x y) : edge p j (pt p x) (pt p y) := by
  unfold edge
  rwa [val_pt h.live.1,val_pt h.live.2]

theorem edge.le (h : edge p j u v) : dist u v ≤ d p j := walk_le (.step h)

end
end Light.Twin
