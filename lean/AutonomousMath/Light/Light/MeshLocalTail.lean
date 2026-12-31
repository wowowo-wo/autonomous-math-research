import Light.MeshLocalRoute

namespace Light
open Set Metric
variable {X : Type*} [MetricSpace X]

theorem MeshRoute.edge_last {E : X → X → Prop} {a b d : ℝ} {x y : X}
    {S : Set (ℝ × X)} (h : MeshRoute E d a b x y S) :
    ∃ z, E z y ∧ dist z y ≤ d := by
  induction h with
  | edge e _ hp hd => exact ⟨_,e,hd⟩
  | join _ _ _ ih => exact ih

namespace MeshSystem
variable (M : MeshSystem X)

theorem level_pos (j : ℕ) : 0 < M.d j := by
  have hex (i : ℕ) : 0 < M.d i ∧ ∃ x y, M.E i x y := by
    induction i with
    | zero =>
      obtain ⟨S,hS⟩ := M.start
      obtain ⟨hp,y,e,_⟩ := hS.edge_first
      exact ⟨hp,_,_,e⟩
    | succ i ih =>
      obtain ⟨_,x,y,e⟩ := ih
      obtain ⟨S,hS⟩ := M.replace i _ _ e 0 (M.d i) (sub_zero _)
      obtain ⟨hp,z,ez,_⟩ := hS.edge_first
      exact ⟨hp,_,_,ez⟩
  exact (hex j).1

theorem fine_after (k : ℕ) (r : ℝ) (hr : 0 < r) :
    ∃ j, M.good (k+j) ∧ M.d (k+j) < r ∧ M.ε (k+j) ≤ r := by
  induction k generalizing r with
  | zero => simpa using M.fine r hr
  | succ k ih =>
    obtain ⟨j,hj,hd,he⟩ := ih (min r (M.d k)) (lt_min hr (M.level_pos k))
    cases j with
    | zero => exact (lt_irrefl _ (hd.trans_le (min_le_right _ _))).elim
    | succ j =>
      rw [show k+(j+1) = k+1+j by omega] at hj hd he
      exact ⟨j,hj,hd.trans_le (min_le_left _ _),he.trans (min_le_left _ _)⟩

/-- All vertices of all rounds, allowing either orientation of incidence. -/
def vertices : Set X := {z | ∃ k x y, M.E k x y ∧ (x = z ∨ y = z)}

theorem incident_fine {z : X} (hz : z ∈ M.vertices) {r : ℝ} (hr : 0 < r) :
    ∃ i x y, M.E i x y ∧ (x = z ∨ y = z) ∧ dist x y ≤ M.d i ∧ M.d i < r := by
  obtain ⟨k,x,y,e,h⟩ := hz
  have inc (j : ℕ) : ∃ u v, M.E (k+1+j) u v ∧ (u = z ∨ v = z) ∧
      dist u v ≤ M.d (k+1+j) := by
    have step (i : ℕ) (u v : X) (he : M.E i u v) (he' : u = z ∨ v = z) :
        ∃ s t, M.E (i+1) s t ∧ (s = z ∨ t = z) ∧ dist s t ≤ M.d (i+1) := by
      obtain ⟨_,route⟩ := M.replace i u v he 0 (M.d i) (sub_zero _)
      rcases he' with h1|h2
      · obtain ⟨_,w,hw,le⟩ := route.edge_first
        exact ⟨_,_,hw,Or.inl h1,le⟩
      obtain ⟨w,hw,le⟩ := route.edge_last
      exact ⟨_,_,hw,Or.inr h2,le⟩
    induction j with
    | zero => exact step k x y e h
    | succ j ih =>
      obtain ⟨u,v,he,he',_⟩ := ih
      exact step _ u v he he'
  obtain ⟨j,_,hj,_⟩ := M.fine_after (k+1) r hr
  obtain ⟨u,v,he,he',le⟩ := inc j
  exact ⟨_,u,v,he,he',le,hj⟩

theorem starting_edge (hd : Dense M.vertices) (o : X) {R : ℝ} (hr : 0 < R) :
    ∃ k x y, M.E k x y ∧ dist x y ≤ M.d k ∧ M.d k ≤ 1 ∧ dist x o + M.d k ≤ R := by
  obtain ⟨z,hz,hzo⟩ := Metric.mem_closure_iff.mp (hd o) (R/3) (by positivity)
  obtain ⟨i,x,y,he,hxy,le,h⟩ := M.incident_fine hz (show 0 < min 1 (R/3) by positivity)
  rw [dist_comm] at hzo
  obtain ⟨h1,h2⟩ := lt_min_iff.mp h
  refine ⟨i,x,y,he,le,h1.le,?_⟩
  rcases hxy with rfl|rfl
  · linarith
  linarith [dist_triangle x y o]

end MeshSystem
end Light
