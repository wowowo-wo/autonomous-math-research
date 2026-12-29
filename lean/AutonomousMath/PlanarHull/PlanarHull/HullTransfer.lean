import PlanarHull.HullInjective
import PlanarHull.Universal

/-! # Transporting a universal cone to an injective extension -/

namespace PlanarHull
noncomputable section
open Filter

variable {A B : Type*} {r : A → A → ℝ} {s : B → B → ℝ}

def ConeData.map (D : ConeData A) (i : A → B) : ConeData B :=
  ⟨i ∘ D.base,D.scale,D.pos,D.grows,D.ultra,D.free⟩

/-- An isometric embedding induces an isometric embedding of pointed cones. -/
theorem ConeData.embed (D : ConeData A) (m : Metric r) (t : Metric s) (i : A → B)
    (preserve : ∀ x y, s (i x) (i y) = r x y) :
    ∃ J : AsymptoticCone m D → AsymptoticCone t (D.map i), Isometry J := by
  let F (p : Representative m D) : Representative t (D.map i) :=
    ⟨i ∘ p.seq,by simpa only [ConeData.map,Function.comp_apply,preserve] using p.bound⟩
  have equal (p q : Representative m D) :
      Dist.dist (F p) (F q) = Dist.dist p q := by
    apply tendsto_nhds_unique ((F p).dist_limit (F q))
    exact (p.dist_limit q).congr fun n => by
      change r (p.seq n) (q.seq n) / D.scale n = s (i (p.seq n)) (i (q.seq n)) / D.scale n
      rw [preserve]
  let J : AsymptoticCone m D → AsymptoticCone t (D.map i) :=
    SeparationQuotient.lift (fun p => SeparationQuotient.mk (F p)) fun p q h =>
      dist_eq_zero.mp ((equal p q).trans h.dist_eq_zero)
  exact ⟨J,isometry_iff_dist_eq.mpr
    (SeparationQuotient.surjective_mk.forall₂.2 fun p q => equal p q)⟩

namespace Series

def extensionData (q : ℕ → A) (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) :
    ConeData A := ⟨q,rate,pos,large,u,hu⟩

/-- The same bounded-sequence supremum metric occurs in a cone of every
injective extension of the grid. The new basepoints are the images of the
original hull basepoints. -/
theorem universal_injective {w : ℤ → ℕ} (m : Metric r) (inj : InjectiveMetric r)
    (j : Pt → A) (grid : ∀ p q, r (j p) (j q) = dist w p q)
    (bands : ∀ n : ℕ, 0 < n → Nonempty (Band w (n*n))) :
    ∃ q : ℕ → A, ∀ u : Ultrafilter ℕ, ∀ hu : (u : Filter ℕ) ≤ atTop,
      ∃ F : Bounded → AsymptoticCone m (extensionData q u hu),
        ∀ x y, IsLUB (Set.range fun i => |x.val i - y.val i|) (Dist.dist (F x) (F y)) := by
  obtain ⟨T,_,iso⟩ := Hull.embed m inj j grid
  obtain ⟨q,h⟩ := universal bands
  refine ⟨T ∘ q,?_⟩
  intro u hu
  obtain ⟨F,hF⟩ := h u hu
  obtain ⟨J,hJ⟩ := (data q u hu).embed (hullMetric w) m T iso
  exact ⟨J ∘ F,fun x y => (hJ.dist_eq (F x) (F y)).symm ▸ hF x y⟩

end Series
end
end PlanarHull
