import Light.MeshReplace
import Light.MeshExtend

namespace Light.MeshSystem
open Set
variable {X : Type*} [MetricSpace X] {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  (M : MeshSystem X) {C : ℝ} {f : X → Y}

/-- Choose the whole sequence of nested path traces. -/
theorem traces (hc : 0 < C) (light : Controls f C) :
    ∃ S : ℕ → Set (ℝ × X), Monotone S ∧
      (∀ j, MeshRoute (M.E j) (M.d j) 0 1 M.source M.target (S j)) ∧
      (∀ j, M.selected C j → ∀ t ∈ Icc (0:ℝ) 1, M.defect f C j (S (j+1)) t) := by
  let R (j : ℕ) := {S | MeshRoute (M.E j) (M.d j) 0 1 M.source M.target S}
  obtain ⟨A,hA⟩ := M.start
  have next (j : ℕ) (S : R j) : ∃ T : R (j+1), S.val ⊆ T.val ∧
      (M.selected C j → ∀ t ∈ Icc (0:ℝ) 1, M.defect f C j T.val t) := by
    obtain ⟨T,hT,hST,err⟩ := M.step hc light j S.property
    exact ⟨⟨T,hT⟩,hST,err⟩
  choose F hF using next
  let S : ∀ j, R j := Nat.rec (motive := fun j => R j) ⟨A,hA⟩ F
  exact ⟨fun j => (S j).val, monotone_nat_of_le_succ (fun j => (hF j (S j)).1),
    fun j => (S j).property, fun j => (hF j (S j)).2⟩

/-- The union of the nested meshes is the graph of a nonexpansive map on
a dense subset of the unit interval. Extend this map using completeness. -/
theorem curve [CompleteSpace X] (hc : 0 < C) (light : Controls f C) :
    ∃ g : ℝ → X, LipschitzWith 1 g ∧
      ∀ j, M.selected C j → ∀ t ∈ Icc (0:ℝ) 1, ∃ a b : ℝ,
        a ≤ t ∧ t ≤ b ∧ b-a = M.d j ∧
        M.τ * M.d j / (4*C) <
          dist (f (g ((a+b)/2))) ((1/2 : ℝ) • (f (g a) + f (g b))) := by
  classical
  obtain ⟨S,mono,path,err⟩ := M.traces hc light
  let D : Set ℝ := {t | ∃ x j, (t,x) ∈ S j}
  let v (t : ℝ) := if ht : t ∈ D then Classical.choose ht else M.source
  have val (t : ℝ) (ht : t ∈ D) : ∃ j, (t,v t) ∈ S j := by
    rw [show v t = Classical.choose ht from dite_eq_left ht]
    exact Classical.choose_spec ht
  have lip (t : ℝ) (ht : t ∈ D) (u : ℝ) (hu : u ∈ D) : dist (v t) (v u) ≤ dist t u := by
    obtain ⟨j,hj⟩ := val t ht
    obtain ⟨k,hk⟩ := val u hu
    exact (path (max j k)).control t _ (mono (le_max_left j k) hj)
      u _ (mono (le_max_right j k) hk)
  have dense : Icc (0:ℝ) 1 ⊆ closure D := by
    intro t ht
    apply Metric.mem_closure_iff.mpr
    intro r hr
    obtain ⟨j,_,dj⟩ := M.small hc r hr
    obtain ⟨u,z,hz,du⟩ := (path j).near t ht
    exact ⟨u,⟨z,j,hz⟩,du.trans_lt dj⟩
  obtain ⟨g,hg,agree⟩ := extend_mesh D v lip dense
  have eq (j : ℕ) (t : ℝ) (z : X) (hz : (t,z) ∈ S j) : g t = z := by
    have ht : t ∈ D := ⟨z,j,hz⟩
    rw [agree t ht ((path j).inside t z hz)]
    obtain ⟨k,hk⟩ := val t ht
    have le := (path (max k j)).control t _ (mono (le_max_left k j) hk)
      t _ (mono (le_max_right k j) hz)
    rw [dist_self] at le
    exact dist_eq_zero.mp (le.antisymm dist_nonneg)
  refine ⟨g,hg,?_⟩
  intro j hj t ht
  obtain ⟨a,b,x,y,z,ha,hb,len,hx,hy,hz,hbad⟩ := err j hj t ht
  refine ⟨a,b,ha,hb,len,?_⟩
  rwa [eq _ _ _ hx,eq _ _ _ hy,eq _ _ _ hz]

end Light.MeshSystem
