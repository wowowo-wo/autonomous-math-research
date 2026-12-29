import IntervalLink.CutContract
import IntervalLink.CutGrid

/-!
# Prefix constraints at one scale

Each label points to a nearest predecessor, independently of the scale.
At a fixed threshold these edges carry each label to a root without ever
leaving the prefix. Contract roots in order of the first prefix in which a
short edge between their classes appears. A root involved in a contraction
has a point at distance between the threshold and twice the threshold.
-/

noncomputable section

namespace IntervalLink.Cut

open Finset
open scoped Classical

variable {V W : Type*} [DecidableEq V] [LinearOrder W]
  {A S : Finset V} {d : V → V → ℝ} {key : V → W} {E : Finset (V × V)}
  {t z s : ℝ} {x y : V}

def Nearest (d : V → V → ℝ) (A : Finset V) (key : V → W) (E : Finset (V × V)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, key y < key x →
    ∃ a ∈ A, key a < key x ∧ (x, a) ∈ E ∧ d x a ≤ d x y

theorem nearest (d : V → V → ℝ) (A : Finset V) (key : V → W) :
    ∃ E : Finset (V × V), E.card ≤ A.card ∧ Nearest d A key E := by
  have pred (x : V) : ∃ a, ∀ y ∈ A, key y < key x →
      a ∈ A ∧ key a < key x ∧ d x a ≤ d x y := by
    let P := A.filter (fun y => key y < key x)
    by_cases h : P.Nonempty
    · obtain ⟨a, ha, hmin⟩ := P.exists_min_image (d x) h
      obtain ⟨ha, he⟩ := mem_filter.mp ha
      exact ⟨a, fun y hy hlt => ⟨ha, he, hmin y (mem_filter.mpr ⟨hy, hlt⟩)⟩⟩
    · exact ⟨x, fun y hy hlt => (h ⟨y, mem_filter.mpr ⟨hy, hlt⟩⟩).elim⟩
  choose f hf using pred
  let B := A.filter (fun x => key (f x) < key x)
  refine ⟨B.image (fun x => (x, f x)), card_image_le.trans (card_le_card (filter_subset _ _)), ?_⟩
  intro x hx y hy hlt
  obtain ⟨ha, he, hle⟩ := hf x y hy hlt
  exact ⟨f x, ha, he, mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, he⟩, rfl⟩, hle⟩

/-- Compatibility on all edges in the prefix with keys at most `p`. -/
def Respects (d : V → V → ℝ) (A : Finset V) (key : V → W) (E : Finset (V × V))
    (s : ℝ) (p : W) (c : V → Prop) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, key x ≤ p → key y ≤ p → (x, y) ∈ E → d x y ≤ s → (c x ↔ c y)

private def Root (d : V → V → ℝ) (A : Finset V) (key : V → W) (s : ℝ) (x : V) : Prop :=
  x ∈ A ∧ ∀ y ∈ A, key y < key x → s < d x y

private structure Leads (d : V → V → ℝ) (A : Finset V) (key : V → W) (E : Finset (V × V))
    (s : ℝ) (x a : V) : Prop where
  mem : a ∈ A
  le : key a ≤ key x
  same : ∀ (p : W), key x ≤ p → ∀ (c : V → Prop), Respects d A key E s p c → (c x ↔ c a)

private theorem root_map (hE : Nearest d A key E) (s : ℝ) :
    ∃ f : V → V, ∀ x ∈ A, Root d A key s (f x) ∧ Leads d A key E s x (f x) := by
  have one (x : V) : ∃ a, x ∈ A → Root d A key s a ∧ Leads d A key E s x a := by
    by_cases hx : x ∈ A
    · have hself : Leads d A key E s x x := ⟨hx, le_rfl, by intros; rfl⟩
      let B := A.filter (Leads d A key E s x)
      obtain ⟨a, ha, hmin⟩ := B.exists_min_image key ⟨x, mem_filter.mpr ⟨hx, hself⟩⟩
      obtain ⟨ha, hxa⟩ := mem_filter.mp ha
      refine ⟨a, fun _ => ⟨⟨ha, ?_⟩, hxa⟩⟩
      intro y hy hlt
      by_contra! hnear
      obtain ⟨b, hb, heb, hed, hle⟩ := hE a ha y hy hlt
      apply heb.not_ge
      apply hmin b
      refine mem_filter.mpr ⟨hb, hb, heb.le.trans hxa.le, ?_⟩
      intro p hp c hc
      exact (hxa.same p hp c hc).trans (hc a ha b hb (hxa.le.trans hp)
        (heb.le.trans (hxa.le.trans hp)) hed (hle.trans hnear))
    · exact ⟨x, fun h => (hx h).elim⟩
  choose f hf using one
  exact ⟨f, hf⟩

omit [DecidableEq V] in
/-- If a root had an empty annulus, its closed ball would have a stable
indicator on all short edges. A second root cannot lie inside the ball. -/
private theorem annulus (hd : Metric d) (hi : Function.Injective key) (hs : 0 < s)
    {a b : V} (hy : y ∈ A) (hxy : d x y ≤ s) (hne : a ≠ b)
    (ha : Root d A key s a) (hb : Root d A key s b)
    (hxa : Leads d A key E s x a) (hyb : Leads d A key E s y b) :
    ∃ w ∈ A, s < d a w ∧ d a w ≤ 2 * s := by
  by_contra! hmiss
  let c := fun i => d a i ≤ s
  have move {i j : V} (hj : j ∈ A) (hij : d i j ≤ s) (h : c i) : c j := by
    change d a i ≤ s at h
    change d a j ≤ s
    by_contra! hf
    linarith [hd.tri a i j, hmiss j hj hf]
  let p := max (key x) (key y)
  have hc : Respects d A key E s p c := by
    intro i hmi j hmj _ _ _ hij
    exact ⟨move hmj hij, move hmi ((hd.symm j i).le.trans hij)⟩
  have hca : c a := (hd.refl a).le.trans hs.le
  have hcx := (hxa.same p (le_max_left _ _) c hc).mpr hca
  have hcb : d a b ≤ s := (hyb.same p (le_max_right _ _) c hc).mp (move hy hxy hcx)
  rcases lt_or_gt_of_ne (hi.ne hne) with hlt | hlt
  · exact (hb.2 a ha.1 hlt).not_ge ((hd.symm b a).le.trans hcb)
  · exact (ha.2 b hb.1 hlt).not_ge hcb

/-- Prefix compression. The nearest predecessor edges are reused at all scales. -/
theorem prefix_step (hd : Metric d) (hA : A ⊆ S) (hi : Function.Injective key)
    (hE : Nearest d A key E) (ht : 0 < t) (hz : 0 < z) (hz' : z ≤ 1)
    (hlo : z * t ≤ s) (hhi : s ≤ 4 * t) :
    ∃ F : Finset (V × V), F.card ≤ 2 * budget d S z t ∧
      ∀ (p : W) (c : V → Prop), Respects d A key (E ∪ F) s p c →
      ∀ x ∈ A, ∀ y ∈ A, key x ≤ p → key y ≤ p → d x y ≤ s → (c x ↔ c y) := by
  obtain ⟨f, hf⟩ := root_map hE s
  let R := A.filter (fun a => Root d A key s a ∧ ∃ w ∈ A, s < d a w ∧ d a w ≤ 2 * s)
  have hR : R.card ≤ 2 * budget d S z t := by
    refine charge hd ht hz hz' ((filter_subset _ _).trans hA) ?_ ?_
    · intro a ha b hb hne
      have ha' := (mem_filter.mp ha).2.1
      have hb' := (mem_filter.mp hb).2.1
      apply hlo.trans_lt
      rcases lt_or_gt_of_ne (hi.ne hne) with h | h
      · rw [hd.symm]
        exact hb'.2 a ha'.1 h
      · exact ha'.2 b hb'.1 h
    · intro a ha
      obtain ⟨w, hw, hw1, hw2⟩ := (mem_filter.mp ha).2.2
      exact ⟨w, hA hw, hlo.trans_lt hw1, by linarith⟩
  let D := (A ×ˢ A).filter (fun e => d e.1 e.2 ≤ s)
  let due := fun e : V × V => max (key e.1) (key e.2)
  have hs := (mul_pos hz ht).trans_le hlo
  obtain ⟨F, hF, hcard, keep⟩ := contract R D due (f ∘ Prod.fst) (f ∘ Prod.snd) (by
    rintro ⟨x, y⟩ hxy hne
    obtain ⟨hmem, hdist⟩ := mem_filter.mp hxy
    obtain ⟨hx, hy⟩ := mem_product.mp hmem
    obtain ⟨ha, hxa⟩ := hf x hx
    obtain ⟨hb, hyb⟩ := hf y hy
    change f x ≠ f y at hne
    refine ⟨mem_filter.mpr ⟨ha.1, ha, annulus hd hi hs hy hdist hne ha hb hxa hyb⟩,
      mem_filter.mpr ⟨hb.1, hb, ?_⟩⟩
    exact annulus hd hi hs hx ((hd.symm y x).le.trans hdist) hne.symm hb ha hyb hxa)
  refine ⟨F, hcard.trans hR, ?_⟩
  intro p c hc x hx y hy hxp hyp hxy
  have he : Respects d A key E s p c :=
    fun i hmi j hmj hip hjp hij => hc i hmi j hmj hip hjp (mem_union_left _ hij)
  have hc' (i : V) (hi' : i ∈ A) (hip : key i ≤ p) : c i ↔ c (f i) :=
    (hf i hi').2.same p hip c he
  apply (hc' x hx hxp).trans
  refine Iff.trans ?_ (hc' y hy hyp).symm
  refine keep p c ?_ (x, y) (mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, hxy⟩) (max_le hxp hyp)
  rintro ⟨i, j⟩ hij hp
  obtain ⟨hmem, hdist⟩ := mem_filter.mp (hF hij)
  obtain ⟨hmi, hmj⟩ := mem_product.mp hmem
  obtain ⟨hip, hjp⟩ := max_le_iff.mp hp
  exact (hc' i hmi hip).symm.trans
    ((hc i hmi j hmj hip hjp (mem_union_right _ hij) hdist).trans (hc' j hmj hjp))

end IntervalLink.Cut
