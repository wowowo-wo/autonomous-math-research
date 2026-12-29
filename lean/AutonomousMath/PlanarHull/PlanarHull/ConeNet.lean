import PlanarHull.Cone

/-! # Metric extensions within bounded distance

For example, in a subdivision with one inserted vertex per modified
edge, every vertex lies within one step of the original grid.
-/

namespace PlanarHull
noncomputable section
open Filter Topology

variable {A B : Type*} {r : A → A → ℝ} {s : B → B → ℝ}

def ConeData.rebase (D : ConeData B) (b : ℕ → A) : ConeData A :=
  ⟨b,D.scale,D.pos,D.grows,D.ultra,D.free⟩

private theorem perturbed_bound (D : ConeData B) {t u : ℕ → ℝ} {K : ℝ}
    (h : ∀ n, u n ≤ t n + K)
    (bound : ∃ C : ℝ, ∀ᶠ n in (D.ultra : Filter ℕ), t n / D.scale n ≤ C) :
    ∃ R : ℝ, ∀ᶠ n in (D.ultra : Filter ℕ), u n / D.scale n ≤ R := by
  obtain ⟨C,hc⟩ := bound
  have zero := (tendsto_const_nhds (x := K)).div_atTop (D.grows.mono_left D.free)
  refine ⟨C + 1,?_⟩
  filter_upwards [hc,zero.eventually_le_const zero_lt_one] with n hn hR
  refine (div_le_div_of_nonneg_right (h n) (D.pos n).le).trans ?_
  rw [add_div]
  exact add_le_add hn hR

/-- A subspace within bounded distance induces an isometry of the pointed
cones for the same scales and ultrafilter, after moving the basepoints. -/
theorem cone_net (m : Metric r) (t : Metric s) (i : A → B)
    (iso : ∀ p q, s (i p) (i q) = r p q)
    {K : ℝ} (near : ∀ b, ∃ p, s (i p) b ≤ K) (D : ConeData B) :
    ∃ b : ℕ → A, Nonempty (AsymptoticCone m (D.rebase b) ≃ᵢ AsymptoticCone t D) := by
  let π (b : B) := (near b).choose
  have close (b : B) : s (i (π b)) b ≤ K := (near b).choose_spec
  let b (n : ℕ) := π (D.base n)
  let E := D.rebase b
  have forward (p : Representative m E) :
      ∃ R : ℝ, ∀ᶠ n in (D.ultra : Filter ℕ),
        s (i (p.seq n)) (D.base n) / D.scale n ≤ R := by
    refine perturbed_bound D (K := K) (t := fun n => r (p.seq n) (b n)) ?_ p.bound
    intro n
    rw [← iso]
    exact (t.tri _ (i (b n)) _).trans (add_le_add_right (close _) _)
  let J (p : Representative m E) : Representative t D := ⟨fun n => i (p.seq n),forward p⟩
  have jdist (p q : Representative m E) :
      Dist.dist (J p) (J q) = Dist.dist p q := by
    apply tendsto_nhds_unique ((J p).dist_limit (J q))
    exact (p.dist_limit q).congr fun n => by
      change r (p.seq n) (q.seq n) / D.scale n = s (i (p.seq n)) (i (q.seq n)) / D.scale n
      rw [iso]
  let f : AsymptoticCone m E → AsymptoticCone t D :=
    SeparationQuotient.lift (fun p => SeparationQuotient.mk (J p)) fun p q h =>
      dist_eq_zero.mp ((jdist p q).trans h.dist_eq_zero)
  have hi : Isometry f := isometry_iff_dist_eq.mpr
    (SeparationQuotient.surjective_mk.forall₂.2 fun p q => jdist p q)
  have onto : Function.Surjective f := by
    intro z
    obtain ⟨q,rfl⟩ := SeparationQuotient.surjective_mk z
    have backward : ∃ R : ℝ, ∀ᶠ n in (D.ultra : Filter ℕ),
        r (π (q.seq n)) (b n) / D.scale n ≤ R := by
      refine perturbed_bound D (K := 2*K) (t := fun n => s (q.seq n) (D.base n)) ?_ q.bound
      intro n
      rw [← iso]
      have c : s (D.base n) (i (b n)) ≤ K := (t.sym ..).trans_le (close _)
      linarith only [c, close (q.seq n), t.tri (i (π (q.seq n))) (q.seq n) (i (b n)),
        t.tri (q.seq n) (D.base n) (i (b n))]
    let p : Representative m E := ⟨fun n => π (q.seq n),backward⟩
    refine ⟨SeparationQuotient.mk p,dist_eq_zero.mp (le_antisymm ?_ dist_nonneg)⟩
    have zero := (tendsto_const_nhds (x := K)).div_atTop (D.grows.mono_left D.free)
    exact le_of_tendsto_of_tendsto' ((J p).dist_limit q) zero
      (fun n => div_le_div_of_nonneg_right (close _) (D.pos n).le)
  exact ⟨b,⟨Equiv.ofBijective f ⟨hi.injective,onto⟩,hi⟩⟩

theorem cone_plane_net {ω : ℕ → ℝ} {w : ℤ → ℕ}
    (sub : Tendsto (fun k : ℕ => ω k / (k:ℝ)) atTop (𝓝 0))
    (upper : ∀ p q : Pt, dist w p q ≤ (man p q : ℝ) + 1 + ω (man p q))
    (m : Metric r) (i : Pt → A) (iso : ∀ p q, r (i p) (i q) = dist w p q)
    {K : ℝ} (near : ∀ a, ∃ p, r (i p) a ≤ K) (D : ConeData A) :
    Nonempty (AsymptoticCone m D ≃ᵢ (ℝ × ℝ)) := by
  obtain ⟨b,⟨j⟩⟩ := cone_net (gridMetric w) m i iso near D
  obtain ⟨g⟩ := cone_plane sub upper (D.rebase b)
  exact ⟨j.symm.trans g⟩

end
end PlanarHull
