import Light.TwinRoutes

namespace Light.Twin
open Set
noncomputable section
variable {p : Plan} {x y z : V} {j : ℕ}

variable {B Y : Type*} [MetricSpace B] [MetricSpace Y] {E : B → B → Prop}
    {a b d K : ℝ} {u v : B} {T : Set (ℝ × B)} {f : B → Y}

theorem path_slopes (h : MeshRoute E d a b u v T)
    (he : ∀ x y, E x y → dist (f x) (f y) ≤ K*d) :
    ∀ t z, (t,z) ∈ T → dist (f u) (f z) ≤ K*(t-a) ∧ dist (f z) (f v) ≤ K*(b-t) := by
  induction h with
  | @edge a b x y e l _ _ =>
    have k := he x y e
    intro t z hz
    simp only [mem_insert_iff,mem_singleton_iff,Prod.mk.injEq] at hz
    rcases hz with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [l,k]
  | @join a b c x y z S U h g ih ig =>
    rintro t w (hw|hw)
    · obtain ⟨a1,a2⟩ := ih _ _ hw
      exact ⟨a1, (dist_triangle _ _ _).trans ((add_le_add a2
        (ig _ _ g.ends.2).1).trans_eq (by ring))⟩
    obtain ⟨b1,b2⟩ := ig _ _ hw
    exact ⟨(dist_triangle _ _ _).trans ((add_le_add (ih _ _ h.ends.2).1
      b1).trans_eq (by ring)),b2⟩

def slopes (M : MeshSystem B) (f : B → Y) :=
  {s : ℝ | ∃ k x y, M.E k x y ∧ s = dist (f x) (f y) / M.d k}

def bounded (M : MeshSystem B) (f : B → Y) (k : ℕ) (K : ℝ) :=
  ∀ x y, M.E k x y → dist (f x) (f y) ≤ K * M.d k

variable (M : MeshSystem B)

theorem backwards {k : ℕ} (h : bounded M f (k+1) K) : bounded M f k K := by
  intro x y e
  obtain ⟨S,s⟩ := M.replace k x y e 0 (M.d k) (sub_zero _)
  simpa using (path_slopes s h _ _ s.ends.2).1

theorem almost_max {L : NNReal} (hf : LipschitzWith L f) :
    ∃ K : ℝ, 0 ≤ K ∧ (∀ k, bounded M f k K) ∧
      ∀ δ : ℝ, 0 < δ → ∃ k, ∀ j ≥ k, ∃ x y, M.E j x y ∧
        (K-δ)*M.d j < dist (f x) (f y) := by
  have h : BddAbove (slopes M f) := by
    refine ⟨(L:ℝ),?_⟩
    rintro _ ⟨k,x,y,e,rfl⟩
    obtain ⟨T,s⟩ := M.replace k x y e 0 (M.d k) (sub_zero _)
    have a : dist x y ≤ M.d k := by
      simpa [dist_comm] using s.prefix_bound s.ends.2
    exact (div_le_iff₀ (M.level_pos k)).mpr
      ((hf.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left a L.coe_nonneg))
  have hb (j) : bounded M f j (sSup (slopes M f)) := by
    intro x y e
    exact (div_le_iff₀ (M.level_pos j)).mp (le_csSup h ⟨j,x,y,e,rfl⟩)
  obtain ⟨T,t⟩ := M.start
  obtain ⟨_,z,e,_⟩ := t.edge_first
  have hne : (slopes M f).Nonempty := ⟨_,0,_,_,e,rfl⟩
  refine ⟨_,(nonneg_of_mul_nonneg_left (dist_nonneg.trans (hb _ _ _ e)) (M.level_pos _)),hb,?_⟩
  intro δ hd
  obtain ⟨s,⟨k,u,v,hk,rfl⟩,hgt⟩ := exists_lt_of_lt_csSup hne (sub_lt_self _ hd)
  refine ⟨k,?_⟩
  intro j hj
  by_contra! bad
  have down : bounded M f k (sSup (slopes M f) - δ) := by
    induction hj with
    | refl => exact bad
    | step _ ih => exact ih (backwards M bad)
  exact ((lt_div_iff₀ (M.level_pos k)).mp hgt).not_ge (down _ _ hk)

end
end Light.Twin
