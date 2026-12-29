import PlanarHull.HullInjective
import PlanarHull.LocalHull

/-! # Injectivity of the extremal hull of an arbitrary nonempty space -/

namespace PlanarHull

variable {A : Type} {r : A → A → ℝ}

private theorem local_coincide {f g : LocalHull r}
    (h : ∀ x, f.val x ≤ g.val x) : f = g := by
  apply Subtype.ext
  funext x
  apply le_antisymm (h x)
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨y,hy⟩ := g.property.2 x ε he
  linarith [f.property.1 x y,h y]

private theorem local_fill {B : Type} {s : B → B → ℝ} (m : Metric r) (t : Metric s)
    (H : B × A → ℝ)
    (cover : Major (fun x y : B × A => r x.2 y.2 - s x.1 y.1) H) :
    ∃ G : B → LocalHull r, (∀ b x, (G b).val x ≤ H (b,x)) ∧
      ∀ a b x, |(G a).val x - (G b).val x| ≤ s a b := by
  obtain ⟨F,le,k⟩ := tighten cover (by intro p; simp [m.diag,t.diag])
    (by intro p q; rw [m.sym,t.sym])
  have shift (a b : B) (x : A) : F (a,x) ≤ F (b,x) + s a b := by
    apply le_of_forall_pos_le_add
    intro ε he
    obtain ⟨⟨c,y⟩,lt⟩ := k.2 (a,x) ε he
    have h := k.1 (b,x) (c,y)
    dsimp only at lt h
    linarith [t.tri b a c,t.sym b a]
  have good (a : B) : Extremal r (fun x => F (a,x)) := by
    constructor
    · intro x y
      simpa only [t.diag,sub_zero] using k.1 (a,x) (a,y)
    intro x ε he
    obtain ⟨⟨b,y⟩,lt⟩ := k.2 (a,x) ε he
    dsimp only at lt
    exact ⟨y,by linarith [shift a b y]⟩
  refine ⟨fun a => ⟨fun x => F (a,x),good a⟩,fun a x => le (a,x),?_⟩
  intro a b x
  change |F (a,x) - F (b,x)| ≤ _
  exact abs_le.mpr ⟨by linarith [shift b a x,t.sym b a],by linarith [shift a b x]⟩

variable [Nonempty A]

/-- Tighten the upper bounds coming from the given values of the map.
The coupling inequality enforces nonexpansiveness across all fibers. -/
theorem local_injective (m : Metric r) : InjectiveMetric (@localDist A r) := by
  intro B I s t i f lip
  have nn (a b : B) : 0 ≤ s a b := by linarith [t.tri a b a,t.sym b a,t.diag a]
  cases isEmpty_or_nonempty I with
  | inl empty =>
    refine ⟨fun _ => localVertex m (Classical.arbitrary A),fun a => isEmptyElim a,?_⟩
    intro x y
    rw [(localMetric m).diag]
    exact nn x y
  | inr full =>
    let H (p : B × A) := sInf (Set.range fun a : I => (f a).val p.2 + s p.1 (i a))
    have cover : Major (fun x y : B × A => r x.2 y.2 - s x.1 y.1) H := by
      rintro ⟨u,x⟩ ⟨v,y⟩
      unfold H
      apply inf_sum (Set.range_nonempty _) (Set.range_nonempty _)
      rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
      have d := (abs_le.mp ((local_eval m (f a) (f b) y).trans (lip a b))).2
      dsimp only
      linarith only [(f a).property.1 x y,d,t.tri (i a) u (i b),t.tri u v (i b),t.sym u (i a)]
    obtain ⟨G,le,bd⟩ := local_fill m t H cover
    refine ⟨G,?_,fun a b => localDist_le _ _ (bd a b)⟩
    intro a
    apply local_coincide
    intro x
    apply (le (i a) x).trans
    have lower : BddBelow (Set.range fun b => (f b).val x + s (i a) (i b)) := by
      refine ⟨0,?_⟩
      rintro _ ⟨b,rfl⟩
      exact add_nonneg ((f b).nn m x) (nn ..)
    exact (csInf_le lower (Set.mem_range_self a)).trans (by simp [t.diag])

theorem local_anchor (m : Metric r) (f : LocalHull r) (p : A) :
    localDist f (localVertex m p) = f.val p := by
  apply le_antisymm
  · apply localDist_le
    intro x
    change |f.val x - r p x| ≤ _
    rw [abs_le]
    constructor <;> linarith [f.property.1 p x,(abs_le.mp (f.lip m p x)).1]
  have h : |f.val p - r p p| ≤ localDist f (localVertex m p) := local_eval m _ _ p
  rwa [m.diag,sub_zero,abs_of_nonneg (f.nn m p)] at h

theorem local_vertex_dist (m : Metric r) (p q : A) :
    localDist (localVertex m p) (localVertex m q) = r p q :=
  local_anchor m _ _

theorem local_rigid (m : Metric r) (g : LocalHull r → LocalHull r)
    (lip : ∀ f h, localDist (g f) (g h) ≤ localDist f h)
    (fixes : ∀ p, g (localVertex m p) = localVertex m p) : ∀ f, g f = f := by
  intro f
  refine local_coincide fun p => ?_
  simpa only [fixes,local_anchor] using lip f (localVertex m p)

end PlanarHull
