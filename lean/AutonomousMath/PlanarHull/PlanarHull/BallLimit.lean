import PlanarHull.Entropy
import PlanarHull.HullInjective
import PlanarHull.Signed

/-! # Maximal normalized distance between the hull of a ball and the ball in an injective extension -/


namespace PlanarHull
noncomputable section


namespace Compare
open Filter Topology

variable {A B : Type*} {r : A → A → ℝ} {s : B → B → ℝ} {w : ℤ → ℕ} {H : ℝ}

def error (r : A → A → ℝ) (s : B → B → ℝ) (a : A) (b : B) (n : ℕ) :=
  gh (inside s b n) (@localDist _ (inside r a n))

theorem feasible (m : Metric r) (l : Metric s) (a : A) (b : B) (n : ℕ) :
    (n : ℝ) ∈ costs (inside s b n) (@localDist _ (inside r a n)) := by
  have := inhabited m a n
  have := inhabited l b n
  have := local_nonempty (metric m a n)
  exact full (metric l b n) (localMetric (metric m a n)) (Nat.cast_nonneg _)
    (diameter l _ _) (local_diameter (metric m a n) (diameter m _ _))

def Packed (w : ℤ → ℕ) (p : ℕ → Pt) :=
  ∀ (n : ℕ), 0 < n → ∃ f : Fin n → Hull w,
      (∀ i, hullDist (f i) (vertex w (p n)) = n) ∧
        ∀ i j, i ≠ j → hullDist (f i) (f j) = 2*(n:ℝ)

theorem diameter_packing (bands : ∀ k : ℕ, 0 < k → Nonempty (Band w (k*k))) :
    ∃ p : ℕ → Pt, Packed w p := by
  let R (n : ℕ) (hn : 0 < n) := (bands (2*n) (by omega)).some
  let p (n : ℕ) : Pt := if h : 0 < n then (R n h).x (2*n*(2*n)) else (0,0)
  refine ⟨p,?_⟩
  intro n hn
  obtain ⟨F,k,base⟩ := (R n hn).signed hn
  refine ⟨k.into,?_,fun i j ne => (k.distance i j).trans (ite_eq_right ne)⟩
  intro i
  unfold p
  rw [dite_eq_left hn,k.anchor,base]

/-- The same grid centers work for every metric space at bounded distance
from that grid and every injective extension of the grid. -/
theorem Packed.maximal {p : ℕ → Pt} (pack : Packed w p) :
    ∀ {A B : Type*} {r : A → A → ℝ} {s : B → B → ℝ} {H : ℝ},
      Metric r → Metric s → InjectiveMetric s →
      ∀ (j : Pt → A) (i : Pt → B),
        (∀ x y, r (j x) (j y) = dist w x y) → (∀ a, ∃ x, r (j x) a ≤ H) →
        (∀ x y, s (i x) (i y) = dist w x y) →
        Tendsto (fun n => error r s (j (p n)) (i (p n)) n / n) atTop (𝓝 1) := by
  intro A B r s H m l inj j i grid near ext
  obtain ⟨g,fixes,isom⟩ := Hull.embed l inj i ext
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    let ε := (1-a)/3
    obtain ⟨K,L,c⟩ := ball_entropy m j grid near ε (by unfold ε;linarith)
    filter_upwards [c,eventually_gt_atTop (Fintype.card (Fin K → Fin (L+1))),
      eventually_gt_atTop 0] with n h large hn
    obtain ⟨paint,small⟩ := h (p n)
    obtain ⟨f,rad,apart⟩ := pack n hn
    have hit (u : Fin n) : s (g (f u)) (i (p n)) ≤ n := by
      rw [← fixes,isom,rad]
    let z (u : Fin n) : ball s (i (p n)) n := ⟨g (f u),hit u⟩
    have sep (u v : Fin n) (ne : u ≠ v) :
        inside s (i (p n)) n (z u) (z v) = 2*(n:ℝ) :=
      (isom _ _).trans (apart u v ne)
    have bd := lower (feasible m l (j (p n)) (i (p n)) n) large z sep paint small
    have hpos : (0:ℝ) < n := Nat.cast_pos.mpr hn
    apply (lt_div_iff₀ hpos).mpr
    exact (mul_lt_mul_of_pos_right (show a < 1-3*ε/2 by unfold ε;linarith) hpos).trans_le bd
  intro a ha
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hpos : (0:ℝ) < n := Nat.cast_pos.mpr hn
  apply lt_of_le_of_lt _ ha
  rw [div_le_iff₀ hpos,one_mul]
  exact upper (feasible m l (j (p n)) (i (p n)) n)

theorem maximal (bands : ∀ k : ℕ, 0 < k → Nonempty (Band w (k*k))) :
    ∃ p : ℕ → Pt, ∀ {A B : Type*} {r : A → A → ℝ} {s : B → B → ℝ} {H : ℝ},
      Metric r → Metric s → InjectiveMetric s →
      ∀ (j : Pt → A) (i : Pt → B),
        (∀ x y, r (j x) (j y) = dist w x y) → (∀ a, ∃ x, r (j x) a ≤ H) →
        (∀ x y, s (i x) (i y) = dist w x y) →
        Tendsto (fun n => error r s (j (p n)) (i (p n)) n / n) atTop (𝓝 1) := by
  obtain ⟨p,pack⟩ := diameter_packing bands
  exact ⟨p,fun m l inj => pack.maximal m l inj⟩

end Compare

end
end PlanarHull
