import Light.TwinApproxSpace
import Light.TwinDoubling

namespace Light.Twin
open Set Metric Filter
universe u
variable {Y Z : Type u} [MetricSpace Y] [MetricSpace Z]
  {z : Y} {r : ℕ → ℝ} {o : Z}

def ConvergesAt (z : Y) (r : ℕ → ℝ) (o : Z) :=
  ∀ R e : ℝ, 0 < R → 0 < e → ∀ᶠ i in atTop, Approx z o (r i) R e

theorem restrict_approx {t R S e d : ℝ} (tp : 0 < t) (rp : 0 < R)
    (dp : 0 < d) (small : 2*d ≤ e) (large : R+e ≤ S) (h : Approx z o t S d) :
    Approx z o t R e := by
  have sub : closedBall z ((R+e)*t) ⊆ closedBall z ((S+d)*t) :=
    closedBall_subset_closedBall (mul_le_mul_of_nonneg_right (by linarith) tp.le)
  obtain ⟨F,hz,hd,hf⟩ := h
  refine ⟨F,hz,fun x hx y hy => (hd x (sub hx) y (sub hy)).trans_le (by linarith),?_⟩
  intro v hv
  obtain ⟨x,hx,near⟩ := hf v (closedBall_subset_closedBall (by linarith : R ≤ S) hv)
  have zmem : z ∈ closedBall z ((S+d)*t) :=
    mem_closedBall.mpr (by rw [dist_self]; exact mul_nonneg (by linarith) tp.le)
  have bound := (abs_lt.mp (hd x hx z zmem)).1
  rw [hz] at bound
  exact ⟨x,mem_closedBall.mpr ((div_le_iff₀ tp).mp (by
    linarith only [bound,near,mem_closedBall.mp hv,dist_triangle (F x) v o,small])),
    near.trans_le (by linarith)⟩

/-- Compactness for pointed rescalings. Closed bounded subsets of
the limit are compact even when the original space is incomplete. -/
theorem doubling_limit (h : Doubling Y) (z : Y) (hr : ∀ i, 0 < r i) :
    ∃ (Z : Type u) (_ : MetricSpace Z) (_ : ProperSpace Z) (o : Z) (φ : ℕ → ℕ),
      StrictMono φ ∧ ConvergesAt z (r ∘ φ) o := by
  let l : Ultrafilter ℕ := Ultrafilter.of atTop
  have le : (l : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  obtain ⟨Z,metric,complete,o,⟨m⟩⟩ := realize z hr l
  have cov := doubling_covers h
  have h₁ (n : ℕ) : ∃ᶠ i in atTop, Approx z o (r i) ((n:ℝ)+1) (1/((n:ℝ)+1)) :=
    (real_approx cov hr m (by positivity) (by positivity)).frequently.filter_mono le
  obtain ⟨φ,hφ,q⟩ := extraction_forall_of_frequently h₁
  refine ⟨Z,metric,proper_model cov hr m,o,φ,hφ,?_⟩
  intro R e rp ep
  have small := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).eventually_lt_const
    (show 0 < e/2 by positivity)
  have large := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (R+e))
  filter_upwards [small,large] with n s g
  exact restrict_approx (hr (φ n)) rp (by positivity) (by linarith) (by linarith) (q n)

end Light.Twin
