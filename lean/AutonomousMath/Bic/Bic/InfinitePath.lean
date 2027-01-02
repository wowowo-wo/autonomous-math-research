import Bic.ExtendVisual

/-! # Uniqueness at infinity from sublinear tracking -/
noncomputable section
open Set Filter Topology
namespace Bic.Rank.Radial

variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
variable {o : X} {p : Y} {u : Z} {F : X → Y} {G : Y → Z} {e : ℝ}
variable {A : Radial X o} {B : Radial Y p} {C : Radial Z u}

def Follows (F : X → Y) (v : A.Visual) (w : B.Visual) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, dist (F (v.val t)) (w.val t) ≤ ε*t

lemma Follows.infinite {v : A.Visual} {w : B.Visual} (h : Follows F v w)
    (hf : Rough F e) (hv : A.Infinite v) : B.Infinite w := by
  rw [B.infinite_iff]
  rintro ⟨y,rfl⟩
  let E := max e (dist (F o) p)
  have hD := (hf.mono (le_max_left e (dist (F o) p))).radial (le_max_right _ _)
  obtain ⟨s,hs,h₁,h₂,h₃⟩ := ((h (1/2) (by norm_num)).and ((eventually_ge_atTop (dist p y)).and
    ((eventually_ge_atTop (0:ℝ)).and (eventually_ge_atTop (4*E + 2*dist p y+1))))).exists
  change dist _ (B.path y s) ≤ _ at hs
  rw [B.stop _ _ h₁] at hs
  have hl := (abs_le.mp (hD (v.val s))).1
  rw [hv _ h₂] at hl
  unfold E at h₃
  linarith only [h₃,hs,hl,dist_triangle_right p (F (v.val s)) y]

lemma Follows.comp {v : A.Visual} {w : B.Visual} {z : C.Visual}
    (h₂ : Follows G w z) (h₁ : Follows F v w) (hg : Rough G e) :
    Follows (G ∘ F) v z := by
  intro ε hε
  filter_upwards [h₁ (ε/3) (by linarith),h₂ (ε/3) (by linarith),eventually_ge_atTop (3*e/ε)]
    with s hs ht he
  simp only [Function.comp_apply]
  linarith only [hs,ht,(div_le_iff₀ hε).mp he,hg.le (F (v.val s)) (w.val s),
    dist_triangle (G (F (v.val s))) (G (w.val s)) (z.val s)]

lemma Follows.close {v : A.Visual} {w : B.Visual} {F' : X → Y} (h : Follows F v w)
    (hd : ∀ x, dist (F' x) (F x) ≤ e) : Follows F' v w := by
  intro ε hε
  filter_upwards [h (ε/2) (by linarith),eventually_ge_atTop (2*e/ε)] with s hs ht
  linarith only [hs,(div_le_iff₀ hε).mp ht,hd (v.val s),
    dist_triangle (F' (v.val s)) (F (v.val s)) (w.val s)]

lemma Follows.unique {v : A.Visual} {w z : B.Visual} (h : Follows F v w) (h' : Follows F v z)
    (hw : B.Infinite w) (hz : B.Infinite z) : w = z := by
  refine Subtype.ext (funext fun t => ?_)
  rcases le_or_gt t 0 with ht|ht
  · rw [← w.property t t le_rfl,← z.property t t le_rfl,B.start _ _ ht,B.start _ _ ht]
  by_contra hne
  let d := dist (w.val t) (z.val t)
  have hd : 0 < d := dist_pos.mpr hne
  let ε := d / (4*t)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨s,h₁,h₂,hs⟩ := ((h ε hε).and ((h' ε hε).and (eventually_ge_atTop t))).exists
  have hs' := ht.trans_le hs
  have hh := B.contract _ _ _ _ (hw _ hs'.le) (hz _ hs'.le) ht.le hs
  rw [w.property _ _ hs,z.property _ _ hs] at hh
  have he : ε*(4*t) = d := div_mul_cancel₀ _ (by positivity)
  have h₃ : dist (w.val s) (z.val s) ≤ 2*ε*s := by
    linarith only [h₁,h₂,dist_triangle_left (w.val s) (z.val s) (F (v.val s))]
  change s*d ≤ _ at hh
  linarith only [hh,mul_le_mul_of_nonneg_left h₃ ht.le,congrArg (fun u : ℝ => u*s) he,
    mul_pos hs' hd]

lemma Follows.refl (v : A.Visual) : Follows (fun x : X => x) v v := by
  intro ε hε
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [dist_self]
  exact mul_nonneg hε.le ht

variable [CompleteSpace Y]

lemma Tracks.follows (h : A.Tracks B F) (hf : Rough F e) (v : A.Visual) :
    Follows F v ((h.compatible hf).lift v) := by
  intro ε hε
  obtain ⟨R,_,hr⟩ := h ε hε
  filter_upwards [eventually_ge_atTop R] with s hs
  apply le_of_tendsto (tendsto_const_nhds.dist ((h.compatible hf).limit v s))
  filter_upwards [eventually_ge_atTop s] with r hsr
  simpa only [v.property s r hsr] using hr s hs (v.val r)

def Tracks.boundary (h : A.Tracks B F) (hf : Rough F e) (v : A.Boundary) : B.Boundary :=
  ⟨(h.compatible hf).lift v.val, (h.follows hf v.val).infinite hf v.property⟩

theorem Tracks.boundary_unique (h : A.Tracks B F) (hf : Rough F e) (v : A.Boundary)
    {w : B.Boundary} (hw : Follows F v.val w.val) : h.boundary hf v = w :=
  Subtype.ext ((h.follows hf v.val).unique hw (h.boundary hf v).property w.property)

end Bic.Rank.Radial
