import PlaneFit.Peak
import PlaneFit.Signs
import PlaneFit.Precision
import PlaneFit.Potentials

/-!
# Height bands from rounded differences

For each directed edge, the upper end of its band dominates the oriented
true increment plus the allowance used in the closed walk bound. Thus the
upper endpoints define feasible difference constraints. Reversing an edge
then supplies the lower endpoint of the same band.
-/

namespace PlaneFit

variable {V : Type*}

/-- Square roots rounded upwards by at most one. The real square root
of a negative input is zero. -/
def Rounded (Q t : V → V → ℝ) : Prop :=
  ∀ i j, Real.sqrt (Q i j) ≤ t i j ∧ t i j ≤ Real.sqrt (Q i j) + 1

/-- Difference constraints using the measured scales, the two rounded
square roots, and the chosen signs. -/
def Bands (r t u s : V → V → ℝ) (Y : V → ℝ) : Prop :=
  ∀ i j, |Y j - Y i - s i j * t i j| ≤ 10^12 * (r i j / (u i j + t i j))

variable {Q r t u s : V → V → ℝ} {h Y : V → ℝ}

private theorem sum_allowance (g f d : V → V → ℝ)
    (he : ∀ i j, g i j + 10^9 * d i j ≤ f i j) (l : Edges V) :
    total g l + 10^9 * total d l ≤ total f l := by
  induction l with
  | nil => simp
  | cons e l ih =>
    obtain ⟨i,j⟩ := e
    rw [total_cons, total_cons, total_cons, mul_add, add_add_add_comm]
    exact add_le_add (he i j) ih

/-- A closed walk estimate for the true oriented increments suffices
for feasibility of the observable bands, for every admissible sign choice. -/
theorem bands_exist (hr : ∀ i j, 3 ≤ r i j)
    (hsym : ∀ i j, r i j = r j i) (htri : ∀ i j k, r i k ≤ r i j + r j k)
    (hdiag : ∀ i j k, r i i ≤ r j k) (hQr : ∀ i j, Q i j ≤ r i j ^ 2)
    (err : ∀ i j, |Q i j - (h j - h i)^2| ≤ 100 * r i j)
    (hs : Signs Q r s) (ht : Rounded Q t) (hu : Rounded r u)
    (htsym : ∀ i j, t i j = t j i) (husym : ∀ i j, u i j = u j i)
    (closed : ∀ {τ : V → V → ℝ}, Control r h τ → ∀ {x : V} {l : Edges V},
      Goes x x l → |total (fun i j => τ i j * (h j - h i)) l| ≤ 10^9 * total (fee r h) l) :
    ∃ Y, Bands r t u s Y := by
  have hp (i j : V) : 0 < r i j := by linarith only [hr i j]
  obtain ⟨τ, hunit, hmatch, hchange⟩ := hs.orientation hp err
  have M : Control r h τ := ⟨hp, hsym, htri, hdiag, hunit, hchange⟩
  let g := fun i j => τ i j * (h j - h i)
  let f := fun i j => s i j * t i j + 10^12 * (r i j / (u i j + t i j))
  have edge (i j : V) : g i j + 10^9 * fee r h i j ≤ f i j := by
    have he := precision_forward (hr i j) (hQr i j) (err i j) (ht i j).1 (ht i j).2
      (hu i j).1 (hu i j).2 (hs.abs_le_one i j) (hunit i j) (hmatch i j)
    unfold g f fee
    linarith only [he, neg_le_abs (s i j * t i j - τ i j * (h j - h i))]
  have nonneg (x : V) (l : Edges V) (p : Goes x x l) : 0 ≤ total f l := by
    apply le_trans _ (sum_allowance g f (fee r h) edge l)
    unfold g
    linarith only [(abs_le.mp (closed M p)).1]
  obtain ⟨Y, potential⟩ := potentials f nonneg
  refine ⟨Y, fun i j => abs_le.mpr ⟨?_, ?_⟩⟩
  · have rev := potential j i
    unfold f at rev
    rw [hs.skew i j, htsym j i, husym j i, hsym j i] at rev
    linarith only [rev]
  · have forward := potential i j
    unfold f at forward
    linarith only [forward]

/-- Every feasible height vector controls the squared residuals using
only the observable upper and lower bounds on the input. -/
theorem Bands.squares (hb : Bands r t u s Y) (hs : Signs Q r s)
    (hQ : ∀ i j, -100 * r i j ≤ Q i j) (hQr : ∀ i j, Q i j ≤ r i j ^ 2)
    (ht : Rounded Q t) (hu : Rounded r u) (hr : ∀ i j, 3 ≤ r i j) :
    ∀ i j, |(Y j - Y i)^2 - Q i j| ≤ 10^26 * r i j := by
  intro i j
  apply precision_reverse (hr i j) (hQr i j) (ht i j).1 (ht i j).2 (hu i j).1
    (hu i j).2 (hQ i j) (hs.abs_le_one i j) _ (hb i j)
  intro high
  rcases hs.large i j high with eq | eq <;> simp [eq]

end PlaneFit
