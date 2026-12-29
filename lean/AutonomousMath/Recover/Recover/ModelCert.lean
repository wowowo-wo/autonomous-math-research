import Recover.ModelGraph
import Recover.GeoRow

/-! # Every certificate supplies a realization

A tight first edge moves strictly closer to the destination. The trail
from the next vertex lies entirely in the smaller closed ball, so the
first edge cannot occur again. Both orientations of a measured entry
are available, even for an asymmetric certificate.
-/

namespace Recover
open Finset
open scoped Classical

variable {X : Type} [Fintype X] {d : Table X} {k : ℕ}

/-- A shortest trail can be assembled by strictly decreasing the
distance remaining to its destination. -/
private theorem tight_routes (g : Fin k → X × X) (w : Fin k → ℝ) (md : Metric d)
    (pos : ∀ i, 0 < w i)
    (step : ∀ x y, x ≠ y → ∃ i z,
      (g i = (x,z) ∨ g i = (z,x)) ∧ d x y = w i + d z y) :
    ∀ x y, ∃ E, Trail g x y E ∧ d x y = ∑ i ∈ E, w i := by
  intro a y
  let Good (x : X) := ∃ E, Trail g x y E ∧ d x y = ∑ i ∈ E, w i ∧
    ∀ i ∈ E, d (g i).1 y ≤ d x y ∧ d (g i).2 y ≤ d x y
  suffices Good a by
    obtain ⟨E, p, len, _⟩ := this
    exact ⟨E, p, len⟩
  by_contra bad
  let S := univ.filter fun x => ¬ Good x
  obtain ⟨x, hx, least⟩ := S.exists_min_image (fun x => d x y)
    ⟨a, mem_filter.mpr ⟨mem_univ _, bad⟩⟩
  have fail := (mem_filter.mp hx).2
  have xy : x ≠ y := by
    rintro rfl
    exact fail ⟨∅, .nil _, by simp [md.diag], by simp⟩
  obtain ⟨i, z, adj, tight⟩ := step x y xy
  have closer : d z y < d x y := by rw [tight]; exact lt_add_of_pos_left _ (pos i)
  have ok : Good z := by
    by_contra miss
    exact closer.not_ge (least z (mem_filter.mpr ⟨mem_univ _, miss⟩))
  obtain ⟨E, p, len, near⟩ := ok
  have fresh : i ∉ E := by
    intro used
    obtain ⟨l, r⟩ := near i used
    rcases adj with e | e
    · exact closer.not_ge (by simpa [e] using l)
    · exact closer.not_ge (by simpa [e] using r)
  refine fail ⟨insert i E, .step i adj fresh p, ?_, ?_⟩
  · rw [sum_insert fresh, ← len, tight]
  · intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · rcases adj with e | e <;> simp [e, closer.le]
    · exact ⟨(near j hj).1.trans closer.le, (near j hj).2.trans closer.le⟩

/-- The measured pairs alone realize the certified metric by shortest
paths. Repeated undirected pairs and diagonal measurements are allowed. -/
theorem Cert.realized {F : Finset (X × X)} (c : Cert d F) (md : Metric d) :
    Realized d F.card := by
  rcases isEmpty_or_nonempty X with empty | nonempty
  · have eq : F = ∅ := eq_empty_of_forall_notMem fun p _ => isEmptyElim p.1
    rw [eq, card_empty]
    exact ⟨fun i => Fin.elim0 i, fun _ => 1, fun _ => zero_lt_one, fun x => isEmptyElim x⟩
  let g : Fin F.card → X × X := fun i => (F.equivFin.symm i).val
  let w : Fin F.card → ℝ := fun i =>
    if (g i).1 = (g i).2 then 1 else d (g i).1 (g i).2
  have pos (i) : 0 < w i := by
    unfold w
    split
    · exact zero_lt_one
    · exact md.pos (by assumption)
  have cost (i) : d (g i).1 (g i).2 ≤ w i := by
    unfold w
    split
    · rename_i h
      rw [h, md.diag]
      exact zero_le_one
    · exact le_rfl
  let R (x z : X) := (x,z) ∈ F ∨ (z,x) ∈ F
  have upper (x y : X) : Geo.Upper R d x y := by
    intro e me agree
    have eq := c e me fun p hp => agree p.1 p.2 (.inl hp)
    exact (congrFun (congrFun eq x) y).le
  have step (x y : X) (xy : x ≠ y) : ∃ i z,
      (g i = (x,z) ∨ g i = (z,x)) ∧ d x y = w i + d z y := by
    obtain ⟨z, hit, ne, tight⟩ := Geo.upper_neighbor md (fun _ _ h => h.symm) xy (upper x y)
    have edge : ∃ i, g i = (x,z) ∨ g i = (z,x) := by
      rcases hit with h | h
      · exact ⟨F.equivFin ⟨(x,z),h⟩, .inl (by simp [g])⟩
      · exact ⟨F.equivFin ⟨(z,x),h⟩, .inr (by simp [g])⟩
    obtain ⟨i, adj⟩ := edge
    refine ⟨i, z, adj, ?_⟩
    have eq : w i = d x z := by
      rcases adj with h | h
      · simp [w, h, Ne.symm ne]
      · simp [w, h, ne, md.symm z x]
    rw [eq, tight]
  have att := tight_routes g w md pos step
  have conn (x y) : ∃ E, Trail g x y E := (att x y).imp fun _ p => p.1
  refine Realized.of_graph g (Function.Embedding.refl X) conn w pos att ?_
  intro x y E p
  have bound (i u v) (adj : g i = (u,v) ∨ g i = (v,u)) : d u y ≤ w i + d v y := by
    have le := cost i
    rcases adj with h | h
    · rw [h] at le
      exact (md.tri u v y).trans (add_le_add le le_rfl)
    · rw [h, md.symm] at le
      exact (md.tri u v y).trans (add_le_add le le_rfl)
  change Trail g x y E at p
  simpa [md.diag] using p.bound w (fun v => d v y) bound

end Recover
