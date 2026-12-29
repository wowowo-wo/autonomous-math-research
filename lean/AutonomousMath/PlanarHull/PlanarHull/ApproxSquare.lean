import PlanarHull.LocalInjective
import PlanarHull.Correspondence

/-! # Approximating the extremal hull by a hyperconvex target -/

namespace PlanarHull

variable {A B : Type} {r : A → A → ℝ} {s : B → B → ℝ} {ε : ℝ}

def Hyperconvex (s : B → B → ℝ) : Prop :=
  ∀ {I : Type} (z : I → B) (R : I → ℝ), (∀ i, 0 ≤ R i) →
    (∀ i j, s (z i) (z j) ≤ R i + R j) → ∃ b, ∀ i, s b (z i) ≤ R i

private theorem near_profile (m : Metric r) (t : Metric s) (hyp : Hyperconvex s)
    (he : 0 ≤ ε) (F : A → B) (err : ∀ x y, |r x y - s (F x) (F y)| ≤ ε)
    (f : LocalHull r) :
    ∃ b, ∀ a, |f.val a - s b (F a)| ≤ 2*ε := by
  have cover (a c : A) : s (F a) (F c) ≤ (f.val a + ε) + (f.val c + ε) := by
    linarith [(abs_le.mp (err a c)).1,f.property.1 a c]
  obtain ⟨b,hb⟩ := hyp F (fun a => f.val a + ε)
    (fun a => add_nonneg (f.nn m a) he) cover
  refine ⟨b,?_⟩
  intro a
  rw [abs_le]
  refine ⟨by linarith [hb a],?_⟩
  apply le_of_forall_pos_le_add
  intro δ hd
  obtain ⟨c,hc⟩ := f.property.2 a δ hd
  linarith only [hc,hb c,(abs_le.mp (err a c)).2,t.tri (F a) b (F c),t.sym (F a) b]

variable [Nonempty A]

/-- A relation comparing extremal functions to distance profiles has
distortion at most six times the error. For surjectivity onto the target,
a vertex corresponding to any nearby source point already suffices. -/
theorem approx_square_bound (m : Metric r) (t : Metric s) (hyp : Hyperconvex s)
    (he : 0 ≤ ε) (F : A → B) (err : ∀ x y, |r x y - s (F x) (F y)| ≤ ε)
    (dense : ∀ b, ∃ a, s b (F a) ≤ ε) :
    Compare.gh (@localDist A r) s ≤ 3*ε := by
  let R (f : LocalHull r) (b : B) := ∀ a, |f.val a - s b (F a)| ≤ 2*ε
  apply Compare.upper
  refine ⟨by linarith,R,near_profile m t hyp he F err,?_,?_⟩
  · intro b
    obtain ⟨x,hx⟩ := dense b
    refine ⟨localVertex m x,?_⟩
    intro a
    change |r x a - s b (F a)| ≤ 2*ε
    rw [abs_le]
    constructor <;> linarith [abs_le.mp (err x a),t.tri b (F x) (F a),
      t.tri (F x) b (F a),t.sym b (F x)]
  · intro f g b c hb hc
    rw [abs_le]
    constructor
    · obtain ⟨a,ha⟩ := dense b
      linarith only [he,ha,abs_le.mp (hb a),abs_le.mp (hc a),
        (abs_le.mp (local_eval m f g a)).1,t.tri b (F a) c,t.sym (F a) c]
    · rw [sub_le_iff_le_add]
      apply localDist_le
      intro a
      rw [abs_le]
      constructor <;> linarith only [he,abs_le.mp (hb a),abs_le.mp (hc a),
        t.tri b c (F a),t.tri c b (F a),t.sym b c]

theorem approx_square (m : Metric r) (t : Metric s) (hyp : Hyperconvex s)
    (he : 0 ≤ ε) (F : A → B) (err : ∀ x y, |r x y - s (F x) (F y)| ≤ ε)
    (dense : ∀ b, ∃ a, s b (F a) ≤ ε) :
    Compare.gh (@localDist A r) s ≤ 10*ε :=
  (approx_square_bound m t hyp he F err dense).trans (by linarith)

end PlanarHull
