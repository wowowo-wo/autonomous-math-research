import Bic.InfinitePath

/-! # Uniformity at infinity without continuity in the interior -/
noncomputable section
open Set Filter Topology
namespace Bic.Rank.Radial

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
variable {o : X} {p : Y} {F : X → Y} {e t δ : ℝ} {n : ℕ}
variable {A : Radial X o} {B : Radial Y p}

lemma observe (A : Radial X o) (t : ℝ) :
    UniformContinuous (fun v : A.Boundary => v.val.val t) :=
  (A.coord t).comp uniformContinuous_subtype_val

lemma ray_contract (B : Radial Y p) (v w : B.Boundary) {s : ℝ} (ht : 0 ≤ t) (hs : t ≤ s) :
    s * dist (v.val.val t) (w.val.val t) ≤ t * dist (v.val.val s) (w.val.val s) := by
  have hh := B.contract _ _ _ _ (v.property s (ht.trans hs)) (w.property s (ht.trans hs)) ht hs
  rwa [v.val.property _ _ hs,w.val.property _ _ hs] at hh

variable [CompleteSpace Y]

lemma Tracks.uniform_error (h : A.Tracks B F) (hf : Rough F e) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in atTop, ∀ v : A.Visual, dist (F (v.val s)) (((h.compatible hf).lift v).val s) ≤ ε*s := by
  obtain ⟨R,_,hr⟩ := h ε hε
  filter_upwards [eventually_ge_atTop R] with s hs
  intro v
  apply le_of_tendsto (tendsto_const_nhds.dist ((h.compatible hf).limit v s))
  filter_upwards [eventually_ge_atTop s] with r hsr
  simpa only [v.property s r hsr] using hr s hs (v.val r)

theorem Tracks.boundary_coord (h : A.Tracks B F) (hf : Rough F e) (t : ℝ) :
    UniformContinuous (fun v => (h.boundary hf v).val.val t) := by
  refine uniform_by_coord (X := X) _ ?_
  intro ε hε
  rcases le_or_gt t 0 with ht|ht
  · refine ⟨_,A.observe 0,1,one_pos,?_⟩
    intro v w _
    have h₀ (x : B.Visual) : x.val t = p := (x.property t t le_rfl).symm.trans (B.start _ _ ht)
    rw [h₀,h₀,dist_self]; exact hε
  let η := ε/(4*t)
  have hη : 0 < η := by unfold η; positivity
  have hη' : η * (4*t) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨s,hs,h₁,h₂⟩ := ((h.uniform_error hf hη).and
    ((eventually_ge_atTop t).and (eventually_ge_atTop ((1+e)/η)))).exists
  refine ⟨_,A.observe s,1,one_pos,?_⟩
  intro v w hclose
  have err (z : A.Boundary) :
      dist (F (z.val.val s)) ((h.boundary hf z).val.val s) ≤ η*s := hs z.val
  have hv := err v
  rw [dist_comm] at hv
  have hfar : dist ((h.boundary hf v).val.val s) ((h.boundary hf w).val.val s) < 3*η*s := by
    linarith only [hv,err w,hclose,hf.le (v.val.val s) (w.val.val s),
      (div_le_iff₀ hη).mp h₂,dist_triangle4 ((h.boundary hf v).val.val s)
      (F (v.val.val s)) (F (w.val.val s)) ((h.boundary hf w).val.val s)]
  have hsp := ht.trans_le h₁
  apply lt_of_mul_lt_mul_left _ hsp.le
  linarith only [B.ray_contract (h.boundary hf v) (h.boundary hf w) ht.le h₁,
    mul_lt_mul_of_pos_left hfar ht,congrArg (fun a : ℝ => a*s) hη',mul_pos hε hsp]

theorem Tracks.boundary_uniform (h : A.Tracks B F) (hf : Rough F e) :
    UniformContinuous (h.boundary hf) :=
  ((uniformContinuous_pi.mpr (h.boundary_coord hf)).subtype_mk
    (fun v => (h.boundary hf v).val.property)).subtype_mk (fun v => (h.boundary hf v).property)

variable [CompleteSpace X]

lemma Tracks.boundary_inverse {G : Y → X} {e' c : ℝ}
    (h : A.Tracks B F) (k : B.Tracks A G) (hf : Rough F e) (hg : Rough G e')
    (hc : ∀ x, dist (G (F x)) x ≤ c) :
    Function.LeftInverse (k.boundary hg) (h.boundary hf) := by
  intro v
  have hv := (k.follows hg (h.boundary hf v).val).comp (h.follows hf v.val) hg
  have h' := hv.close (F' := fun x => x) (e := c) (fun x => by rw [dist_comm]; exact hc x)
  exact Subtype.ext (h'.unique (Follows.refl v.val)
    (k.boundary hg (h.boundary hf v)).property v.property)

/-- A rough isometry induces a uniform homeomorphism on infinite paths,
uniquely determined by the requirement of sublinear tracking. -/
theorem rough_boundary {m : ℕ} {δ' : ℝ} (A : Radial X o) (B : Radial Y p)
    (hx : JL X (m+1) δ') (hx' : 0 ≤ δ') (hy : JL Y (n+1) δ) (hy' : 0 ≤ δ)
    (hf : Rough F e) :
    ∃ φ : A.Boundary ≃ᵤ B.Boundary, ∀ v : A.Boundary, ∀ w : B.Boundary,
      φ v = w ↔ Follows F v.val w.val := by
  obtain ⟨G,hg,hfg,hgf⟩ := hf.inverse
  have h := A.tracks B hy hy' hf
  have k := B.tracks A hx hx' hg
  refine ⟨{ toFun := h.boundary hf
            invFun := k.boundary hg
            left_inv := h.boundary_inverse k hf hg hgf
            right_inv := k.boundary_inverse h hg hf hfg
            uniformContinuous_toFun := h.boundary_uniform hf
            uniformContinuous_invFun := k.boundary_uniform hg },?_⟩
  intro v w
  exact ⟨fun hw => hw ▸ h.follows hf v.val,h.boundary_unique hf v⟩

end Bic.Rank.Radial
