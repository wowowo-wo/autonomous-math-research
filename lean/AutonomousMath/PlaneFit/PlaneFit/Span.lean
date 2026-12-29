import PlaneFit.Trail
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod

/-!
# Vertices and ranges of walks

The vertex list includes both endpoints, even for a walk with no edges.
The distance bound is for distinct vertices because diagonal lengths
may be positive.
-/

namespace PlaneFit

variable {V : Type*}

/-- Initial vertex followed by the successive destinations. -/
def verts (x : V) (l : Edges V) : List V := x :: l.map Prod.snd

variable {x y z i j : V} {a b : Edges V}

@[simp] theorem verts_nil (x : V) : verts x [] = [x] := rfl

@[simp] theorem verts_cons (x y : V) (a : Edges V) :
    verts x ((x, y) :: a) = x :: verts y a := rfl

theorem Goes.end_mem (p : Goes x y a) : y ∈ verts x a := by
  induction p with
  | stop => exact List.mem_cons_self
  | next _ ih => exact List.mem_cons_of_mem _ ih

theorem verts_append (p : Goes x y a) (_q : Goes y z b) (i : V) :
    i ∈ verts x (a ++ b) ↔ i ∈ verts x a ∨ i ∈ verts y b := by
  have h : verts x (a ++ b) = verts x a ++ b.map Prod.snd := by simp [verts]
  rw [h, List.mem_append]
  change _ ↔ _ ∨ i ∈ y :: b.map Prod.snd
  rw [List.mem_cons]
  constructor
  · exact fun hi => hi.imp_right Or.inr
  · rintro (hi | rfl | hi)
    · exact .inl hi
    · exact .inl p.end_mem
    · exact .inr hi

theorem Goes.edge_mem (p : Goes x y a) (h : (i, j) ∈ a) :
    i ∈ verts x a ∧ j ∈ verts x a := by
  induction p with
  | stop => cases h
  | next _ ih =>
    rcases List.mem_cons.mp h with he | ht
    · cases he
      exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
    · obtain ⟨hi, hj⟩ := ih ht
      exact ⟨List.mem_cons_of_mem _ hi, List.mem_cons_of_mem _ hj⟩

/-- The walk bounds the distance between any two distinct vertices on it.
When the new edge ends at the target, no diagonal length needs to be added. -/
theorem Goes.distance {r : V → V → ℝ} (p : Goes x y a)
    (hr : ∀ i j, 0 < r i j) (hs : ∀ i j, r i j = r j i)
    (ht : ∀ i j k, r i k ≤ r i j + r j k)
    (hi : i ∈ verts x a) (hj : j ∈ verts x a) (ne : i ≠ j) :
    r i j ≤ total r a := by
  induction p generalizing i j with
  | stop x =>
    exact (ne ((List.mem_singleton.mp hi).trans (List.mem_singleton.mp hj).symm)).elim
  | @next x y z l _ ih =>
    have head (v : V) (hv : v ∈ verts y l) : r x v ≤ r x y + total r l := by
      by_cases hy : y = v
      · subst v
        exact le_add_of_nonneg_right (total_nn (fun u v => (hr u v).le) l)
      · exact (ht x y v).trans (add_le_add_right (ih List.mem_cons_self hv hy) _)
    rw [total_cons]
    rw [verts_cons, List.mem_cons] at hi hj
    rcases hi with he | hi
    · subst i
      exact head j (hj.resolve_left ne.symm)
    rcases hj with he | hj
    · subst j
      rw [hs]
      exact head i hi
    · exact (ih hi hj ne).trans (le_add_of_nonneg_left (hr x y).le)

/-- Two visited vertices attain the largest absolute height difference. -/
theorem verts_span (h : V → ℝ) (x : V) (a : Edges V) :
    ∃ i ∈ verts x a, ∃ j ∈ verts x a,
      ∀ u ∈ verts x a, ∀ v ∈ verts x a, |h v - h u| ≤ |h j - h i| := by
  classical
  let s := (verts x a).toFinset
  have hx : x ∈ s := List.mem_toFinset.mpr List.mem_cons_self
  have hn : (s ×ˢ s).Nonempty := ⟨(x, x), Finset.mem_product.mpr ⟨hx, hx⟩⟩
  obtain ⟨⟨i, j⟩, hij, hmax⟩ :=
    Finset.exists_max_image (s ×ˢ s) (fun p => |h p.2 - h p.1|) hn
  obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
  refine ⟨i, List.mem_toFinset.mp hi, j, List.mem_toFinset.mp hj, fun u hu v hv => ?_⟩
  exact hmax (u, v) (Finset.mem_product.mpr ⟨List.mem_toFinset.mpr hu, List.mem_toFinset.mpr hv⟩)

end PlaneFit
