import Bic.Lift

/-! # The tight span of a nonempty pseudometric space

We use the minimal dominating functions of Isbell's tight span, as in
U. Lang, *Injective hulls of certain discrete metric spaces and groups*, §3.
A pointwise infimum argument gives hyperconvexity directly. No separation
assumption on the input distances is needed.
-/
noncomputable section
open Set
namespace Bic
namespace Span

/-- The input data. Distinct labels may have distance zero. -/
structure Data (α : Type*) where
  d : α → α → ℝ
  self : ∀ a, d a a = 0
  comm : ∀ a b, d a b = d b a
  tri : ∀ a b c, d a c ≤ d a b + d b c

variable {α : Type*} {D : Data α}

theorem Data.nonneg (D : Data α) (a b : α) : 0 ≤ D.d a b := by
  linarith only [D.self a, D.comm a b, D.tri a b a]

def Dom (D : Data α) (f : α → ℝ) : Prop := ∀ a b, D.d a b ≤ f a + f b

theorem Dom.nonneg {f : α → ℝ} (hf : Dom D f) (a : α) : 0 ≤ f a := by
  linarith only [D.self a, hf a a]

structure Point (D : Data α) where
  val : α → ℝ
  minimal : Minimal (Dom D) val

theorem Point.ext {f g : Point D} (he : ∀ a, f.val a = g.val a) : f = g := by
  cases f
  cases g
  congr
  exact funext he

theorem Point.dom (f : Point D) : Dom D f.val := f.minimal.prop

/-- Pointwise infima of a nonempty family preserve domination provided
the domination inequality also holds between different indices. -/
private theorem common_lower {ι : Type*} {S : Set ι} (hne : S.Nonempty) (F : ι → α → ℝ)
    (hm : ∀ i ∈ S, ∀ j ∈ S, ∀ a b, D.d a b ≤ F i a + F j b) :
    ∃ g : α → ℝ, Dom D g ∧ ∀ i ∈ S, g ≤ F i := by
  let V (a : α) := (fun i => F i a) '' S
  have hn (a : α) : (V a).Nonempty := hne.image _
  have hb (a : α) : BddBelow (V a) := by
    refine ⟨0,?_⟩
    rintro _ ⟨i,hi,rfl⟩
    exact Dom.nonneg (D := D) (f := F i) (hm i hi i hi) a
  let g := fun a => sInf (V a)
  refine ⟨g,?_,fun i hi a => csInf_le (hb a) ⟨i,hi,rfl⟩⟩
  intro a b
  apply sub_le_iff_le_add.mp
  apply le_csInf (hn a)
  rintro _ ⟨i,hi,rfl⟩
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
  apply le_csInf (hn b)
  rintro _ ⟨j,hj,rfl⟩
  exact sub_le_iff_le_add'.mpr (hm i hi j hj a b)

/-- Zorn's lemma produces a tight span point beneath any dominating function. -/
theorem exists_point {f : α → ℝ} (hf : Dom D f) :
    ∃ p : Point D, p.val ≤ f := by
  have lower : ∀ S ⊆ {g | Dom D g}, IsChain (fun g h => h ≤ g) S →
      ∀ g ∈ S, ∃ u ∈ {g | Dom D g}, ∀ h ∈ S, u ≤ h := by
    intro S hS hc g hg
    apply common_lower (D := D) (S := S) ⟨g,hg⟩ (fun h => h)
    intro i hi j hj a b
    rcases hc.total hi hj with h | h
    · exact ((show Dom D j from hS hj) a b).trans (add_le_add_left (h a) _)
    · exact ((show Dom D i from hS hi) a b).trans (add_le_add_right (h b) _)
  obtain ⟨g,hgf,hm⟩ := zorn_ge_nonempty₀ _ lower f hf
  exact ⟨⟨g,hm⟩,hgf⟩

/-- Reducing just one coordinate shows that no admissible value for it
can lie strictly below the extremal value. -/
theorem Point.coordinate_le (f : Point D) (a : α) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ b, D.d a b ≤ r + f.val b) : f.val a ≤ r := by
  classical
  by_contra! hlt
  let g := fun b => if b = a then r else f.val b
  have hle : g ≤ f.val := by
    intro b
    by_cases hb : b = a
    · simpa [g,hb] using hlt.le
    · simp [g,hb]
  have hd : Dom D g := by
    intro b c
    by_cases hb : b = a
    · subst b
      by_cases hc : c = a
      · subst c
        simpa [g,D.self] using add_nonneg hr hr
      · simpa [g,hc] using h c
    · by_cases hc : c = a
      · subst c
        rw [D.comm,add_comm]
        simpa [g,hb] using h b
      · simpa [g,hb,hc] using f.dom b c
  have he := f.minimal.2 hd hle a
  exact hlt.not_ge (by simpa [g] using he)

theorem Point.lipschitz (f : Point D) (a b : α) : f.val a ≤ D.d a b + f.val b := by
  apply f.coordinate_le a (add_nonneg (D.nonneg a b) (f.dom.nonneg b))
  intro c
  linarith only [D.tri a b c, f.dom b c]

/-- Canonical distance profiles are extremal. -/
def embed (D : Data α) (a : α) : Point D where
  val := D.d a
  minimal := by
    constructor
    · intro b c
      rw [D.comm a b]
      exact D.tri b a c
    · intro g hg hle b
      have he := hle a
      rw [D.self] at he
      exact (hg a b).trans (by linarith only [he])

variable [Nonempty α]

/-- The uniform distance is finite even if every individual profile is unbounded. -/
def gap (f g : Point D) := ⨆ a, |f.val a - g.val a|

theorem coord_gap (f g : Point D) (a : α) : |f.val a - g.val a| ≤ gap f g := by
  obtain ⟨b⟩ := ‹Nonempty α›
  apply le_ciSup (f := fun a => |f.val a - g.val a|) _ a
  refine ⟨f.val b + g.val b, ?_⟩
  rintro _ ⟨t,rfl⟩
  apply abs_sub_le_iff.mpr
  exact ⟨by linarith only [f.lipschitz t b, g.dom t b],
    by linarith only [g.lipschitz t b, f.dom t b]⟩

instance pointMetric : MetricSpace (Point D) where
  dist := gap
  dist_self f := by
    obtain ⟨a⟩ := ‹Nonempty α›
    refine le_antisymm (ciSup_le (fun _ => by simp)) ?_
    exact (abs_nonneg _).trans (coord_gap f f a)
  dist_comm f g := by
    unfold gap
    exact congrArg iSup (funext fun a => abs_sub_comm (f.val a) (g.val a))
  dist_triangle f g h := by
    apply ciSup_le
    intro a
    exact (abs_sub_le (f.val a) (g.val a) (h.val a)).trans
      (add_le_add (coord_gap f g a) (coord_gap g h a))
  eq_of_dist_eq_zero := by
    intro f g he
    apply Point.ext
    intro a
    exact sub_eq_zero.mp (abs_nonpos_iff.mp ((coord_gap f g a).trans_eq he))

/-- Extremality implies that a one-sided comparison controls both directions. -/
theorem dist_le_of_le (f g : Point D) {r : ℝ} (hr : 0 ≤ r)
    (hl : ∀ a, f.val a ≤ g.val a + r) : dist f g ≤ r := by
  change gap f g ≤ r
  apply ciSup_le
  intro a
  refine abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr (hl a), ?_⟩
  apply sub_le_iff_le_add'.mpr
  apply g.coordinate_le a (add_nonneg (f.dom.nonneg a) hr)
  intro b
  linarith only [f.dom a b,hl b]

theorem dist_embed (f : Point D) (a : α) : dist f (embed D a) = f.val a := by
  apply le_antisymm
  · apply dist_le_of_le _ _ (f.dom.nonneg a)
    intro b
    change f.val b ≤ D.d a b + f.val a
    rw [D.comm]
    exact f.lipschitz b a
  · have hl := (le_abs_self _).trans (coord_gap f (embed D a) a)
    change f.val a - D.d a a ≤ dist f (embed D a) at hl
    rwa [D.self,sub_zero] at hl

theorem embed_tight (D : Data α) : Tight (embed D) := by
  intro f g h
  have hle : g.val ≤ f.val := by
    intro a
    simpa only [dist_embed] using h a
  have he := le_antisymm hle (f.minimal.2 g.dom hle)
  exact Point.ext (fun a => congrFun he a)

/-- For each prescribed ball, raise the center profile by the radius. The
radius inequalities make the pointwise infimum a dominating function.
Every minimal profile below it belongs to all of the balls. -/
theorem point_hyper (D : Data α) : Hyper (Point D) := by
  intro B hB
  rcases B.eq_empty_or_nonempty with rfl | hn
  · obtain ⟨a⟩ := ‹Nonempty α›
    exact ⟨embed D a, fun _ hb => False.elim hb⟩
  let F := fun p : Point D × ℝ => fun a => p.1.val a + p.2
  have hm : ∀ i ∈ B, ∀ j ∈ B, ∀ a b, D.d a b ≤ F i a + F j b := by
    intro i hi j hj a b
    have he := (le_abs_self _).trans ((coord_gap i.1 j.1 b).trans (hB i hi j hj))
    unfold F
    linarith only [i.1.dom a b,he]
  obtain ⟨f,hf,hbelow⟩ := common_lower hn F hm
  obtain ⟨p,hp⟩ := exists_point hf
  refine ⟨p, ?_⟩
  intro i hi
  have hn₀ := hB i hi i hi
  rw [dist_self] at hn₀
  exact dist_le_of_le p i.1 (by linarith only [hn₀]) (hp.trans (hbelow i hi))

end Span

/-- Every nonempty pseudometric admits a distance-preserving map into a
hyperconvex metric space in which the image is tight. -/
theorem pseudoHull (α : Type) [Nonempty α] (d : α → α → ℝ)
    (self : ∀ a, d a a = 0) (comm : ∀ a b, d a b = d b a)
    (tri : ∀ a b c, d a c ≤ d a b + d b c) :
    ∃ X : Type, ∃ _ : MetricSpace X, Hyper X ∧ ∃ i : α → X,
      (∀ a b, dist (i a) (i b) = d a b) ∧ Tight i := by
  let D : Span.Data α := ⟨d,self,comm,tri⟩
  exact ⟨Span.Point D, Span.pointMetric, Span.point_hyper D, Span.embed D,
    fun a b => Span.dist_embed (Span.embed D a) b, Span.embed_tight D⟩

end Bic
