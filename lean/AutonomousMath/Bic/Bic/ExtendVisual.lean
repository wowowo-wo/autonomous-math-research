import Bic.Truncation

/-! # The visual closure under changes of radial system and of basepoint -/
noncomputable section
open Set Filter Topology
namespace Bic.Rank.Radial

variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
variable {o : X} {p : Y} {u : Z} {F : X → Y} {G : Y → Z}
variable {A : Radial X o} {B : Radial Y p} {C : Radial Z u}

/-- Control of a single coordinate by a single, possibly much later, coordinate. -/
lemma uniform_by_coord {D : Type*} [UniformSpace D] (f : D → Y)
    (h : ∀ ε : ℝ, 0 < ε → ∃ g : D → X, UniformContinuous g ∧
      ∃ d > 0, ∀ x y, dist (g x) (g y) < d → dist (f x) (f y) < ε) :
    UniformContinuous f := by
  rw [uniformContinuous_def]
  intro s hs
  obtain ⟨ε,hε,h₁⟩ := Metric.mem_uniformity_dist.mp hs
  obtain ⟨g,hg,d,hd,h₂⟩ := h ε hε
  have h₃ := uniformContinuous_def.mp hg {z | dist z.1 z.2 < d}
    (Metric.uniformity_basis_dist.mem_of_mem hd)
  exact mem_of_superset h₃ (fun z hz => h₁ (h₂ _ _ hz))

variable [CompleteSpace Y]

theorem CompatibleMap.uniform (h : A.CompatibleMap B F) (hf : UniformContinuous F) :
    UniformContinuous h.lift := by
  have h₁ : UniformContinuous h.value := by
    apply uniformContinuous_pi.mpr
    intro t
    refine uniform_by_coord (X := X) _ ?_
    intro ε hε
    obtain ⟨r,hr⟩ := (h.estimate t (show 0 < ε/4 by linarith)).exists
    obtain ⟨d,hd,hg⟩ := Metric.uniformContinuous_iff.mp hf (ε/4) (by linarith)
    refine ⟨fun z => z.val r,A.coord r,d,hd,?_⟩
    intro z w hzw
    have hh := hg hzw
    have hz : dist (B.path (F (z.val r)) t) (h.value z t) ≤ ε/4 := hr z
    have hw : dist (B.path (F (w.val r)) t) (h.value w t) ≤ ε/4 := hr w
    rw [dist_comm] at hz
    linarith only [hz,hw,hh,B.projection t (F (z.val r)) (F (w.val r)),
      dist_triangle4 (h.value z t) (B.path (F (z.val r)) t) (B.path (F (w.val r)) t) (h.value w t)]
  exact h₁.subtype_mk (fun z => (h.lift z).property)

lemma CompatibleMap.unique (h : A.CompatibleMap B F) (hf : UniformContinuous F)
    {g : A.Visual → B.Visual} (hg : Continuous g)
    (he : ∀ x, g (A.point x) = B.point (F x)) : g = h.lift :=
  A.dense.equalizer hg (h.uniform hf).continuous (funext fun x => (he x).trans (h.point x).symm)

variable [CompleteSpace X]

lemma CompatibleMap.inverse {G : Y → X} (h : A.CompatibleMap B F) (k : B.CompatibleMap A G)
    (hf : UniformContinuous F) (hg : UniformContinuous G)
    (hgf : Function.LeftInverse G F) : Function.LeftInverse k.lift h.lift := by
  have he : k.lift ∘ h.lift = id := by
    apply A.dense.equalizer ((k.uniform hg).continuous.comp (h.uniform hf).continuous) continuous_id
    funext x
    simp only [Function.comp_apply,h.point,k.point,hgf x,id_eq]
  exact fun x => congrFun he x

/-- Uniform equivalence of the full visual closures. -/
def CompatibleMap.equiv {G : Y → X} (h : A.CompatibleMap B F) (k : B.CompatibleMap A G)
    (hf : UniformContinuous F) (hg : UniformContinuous G)
    (hgf : Function.LeftInverse G F) (hfg : Function.LeftInverse F G) : A.Visual ≃ᵤ B.Visual where
  toFun := h.lift
  invFun := k.lift
  left_inv := h.inverse k hf hg hgf
  right_inv := k.inverse h hg hf hfg
  uniformContinuous_toFun := h.uniform hf
  uniformContinuous_invFun := k.uniform hg

variable {n : ℕ} {δ : ℝ}

/-- All radial systems and basepoints on the same space give the same closure
by an extension fixing the interior pointwise. -/
def change (h : JL X (n+1) δ) (hd : 0 ≤ δ) (A : Radial X o) {o' : X} (D : Radial X o') :
    A.Visual ≃ᵤ D.Visual :=
  ((A.tracks D h hd (Rough.id X)).compatible (Rough.id X)).equiv
    ((D.tracks A h hd (Rough.id X)).compatible (Rough.id X))
    uniformContinuous_id uniformContinuous_id (fun _ => rfl) (fun _ => rfl)

@[simp] lemma change_point (h : JL X (n+1) δ) (hd : 0 ≤ δ) (A : Radial X o)
    {o' : X} (D : Radial X o') (x : X) : change h hd A D (A.point x) = D.point x :=
  ((A.tracks D h hd (Rough.id X)).compatible (Rough.id X)).point x

theorem change_unique (h : JL X (n+1) δ) (hd : 0 ≤ δ)
    {o' : X} {D : Radial X o'} {f : A.Visual → D.Visual} (hc : Continuous f)
    (hp : ∀ x, f (A.point x) = D.point x) : f = change h hd A D :=
  A.dense.equalizer hc (change h hd A D).continuous
    (funext fun x => (hp x).trans (change_point h hd A D x).symm)

end Bic.Rank.Radial
