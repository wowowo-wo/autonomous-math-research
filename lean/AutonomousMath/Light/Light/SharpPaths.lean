import Light.RadialBase

namespace Light.Sharp
open Set

abbrev P := ℝ × ℝ

def strip (a b : ℝ) (f : ℝ → ℝ) : Set P :=
  (fun x => (x,f x)) '' Icc a b

/-- A polygonal route inside S. Each piece is a graph of slope at most one. -/
inductive Route (S : Set P) : P → P → ℝ → Prop where
  | line {a b x y : ℝ} {f : ℝ → ℝ} (hf : LipschitzWith 1 f)
      (hs : strip a b f ⊆ S) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
      Route S (x,f x) (y,f y) (dist x y)
  | join {x y z : P} {s t : ℝ} (h : Route S x y s) (k : Route S y z t) :
      Route S x z (s+t)

variable {S T : Set P} {x y : P} {s : ℝ}

theorem Route.mono (h : Route S x y s) (hst : S ⊆ T) : Route T x y s := by
  induction h with
  | line hf hs hx hy => exact .line hf (hs.trans hst) hx hy
  | join _ _ ih ik => exact .join ih ik

theorem Route.symm (h : Route S x y s) : Route S y x s := by
  induction h with
  | @line _ _ x y f hf hs hx hy => rw [dist_comm]; exact .line hf hs hy hx
  | join _ _ ih ik => rw [add_comm]; exact .join ik ih

theorem Route.bound (h : Route S x y s) : dist x y ≤ s := by
  induction h with
  | @line a b x y f hf hs hx hy =>
    rw [Prod.dist_eq]
    exact max_le le_rfl (by simpa using hf.dist_le_mul x y)
  | @join x y z _ _ _ _ ih ik => exact (dist_triangle x y z).trans (add_le_add ih ik)

theorem Route.mem (h : Route S x y s) : x ∈ S ∧ y ∈ S := by
  induction h with
  | line hf hs hx hy => exact ⟨hs ⟨_,hx,rfl⟩,hs ⟨_,hy,rfl⟩⟩
  | join _ _ ih ik => exact ⟨ih.1,ik.2⟩

def Linked (S : Set P) : Prop := ∀ x ∈ S, ∀ y ∈ S, ∃ s, Route S x y s

structure Net (S : Set P) where
  val : P
  mem : val ∈ S

noncomputable def cost (x y : Net S) := sInf {s | Route S x.val y.val s}

variable {u v w : Net S}

theorem cost_le (h : Route S u.val v.val s) : cost u v ≤ s :=
  csInf_le ⟨0, fun _ (ha : Route S _ _ _) => dist_nonneg.trans ha.bound⟩ h

theorem cost_lb (c : Linked S) (u v : Net S) : dist u.val v.val ≤ cost u v :=
  le_csInf (c _ u.mem _ v.mem) fun _ (h : Route S _ _ _) => h.bound

theorem cost_flip (c : Linked S) (u v : Net S) : cost u v ≤ cost v u :=
  le_csInf (c _ v.mem _ u.mem) fun _ (h : Route S _ _ _) => cost_le h.symm

theorem cost_tri (c : Linked S) (u v w : Net S) :
    cost u w ≤ cost u v + cost v w := by
  rw [← sub_le_iff_le_add]
  refine le_csInf (c _ u.mem _ v.mem) ?_
  intro s hs
  rw [sub_le_comm]
  refine le_csInf (c _ v.mem _ w.mem) ?_
  intro t ht
  rw [sub_le_iff_le_add,add_comm]
  exact cost_le (Route.join hs ht)

theorem Route.start (h : Route S x y s) : Route S x x 0 := by
  induction h with
  | @line a b x y f hf hs hx hy =>
    simpa using Route.line hf hs hx hx
  | join _ _ ih ik => exact ih

@[instance_reducible] noncomputable def netMetric (c : Linked S) : MetricSpace (Net S) where
  dist := cost
  dist_self x := by
    obtain ⟨_,h⟩ := c _ x.mem _ x.mem
    exact le_antisymm (cost_le h.start) (dist_nonneg.trans (cost_lb c x x))
  dist_comm u v := le_antisymm (cost_flip c u v) (cost_flip c v u)
  dist_triangle := cost_tri c
  eq_of_dist_eq_zero := by
    intro u v h
    have hv := dist_eq_zero.mp (le_antisymm ((cost_lb c u v).trans h.le) dist_nonneg)
    cases u; cases v; congr

end Light.Sharp
