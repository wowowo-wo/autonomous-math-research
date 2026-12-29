import MergeRanks.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Necessary ranks and sample size

Restriction to a smaller ground set keeps an ambiguity if the set contains
a pair whose relation changed. For the size and gap bounds we use the same
construction, exchanging two labels in equal parts.
-/

namespace MergeRanks

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} {U : Finset ℕ}

section Restriction

omit [Fintype V] in
/-- Replacing each color by one of its labels preserves all counts. -/
private theorem representatives {A : Type*} [DecidableEq A] [Nonempty V] (f : V → A) :
    ∃ g : V → V, (∀ x y, g x = g y ↔ f x = f y) ∧
      ∀ S : Finset V, (S.image g).card = (S.image f).card := by
  refine ⟨Function.invFun f ∘ f, ?_, ?_⟩
  · intro x y
    constructor
    · intro h
      have h' := congrArg f h
      simpa only [Function.comp_apply, Function.invFun_eq (f := f) (b := f x) ⟨x, rfl⟩,
        Function.invFun_eq (f := f) (b := f y) ⟨y, rfl⟩] using h'
    · exact congrArg (Function.invFun f)
  · intro S
    rw [← image_image]
    apply card_image_of_injOn
    apply Set.LeftInvOn.injOn (f₁' := f)
    intro z hz
    obtain ⟨i, _, hi⟩ := mem_image.mp hz
    exact Function.invFun_eq ⟨i, hi⟩

/-- Restrict two candidate partitions to a set of the prescribed size through
the pair in question. The original labels and colors may be different types. -/
private theorem restrict_pair {W A : Type*} [Fintype W] [DecidableEq W] [DecidableEq A]
    (sep : Separates V k U) (hn : 2 ≤ Fintype.card V) (hw : Fintype.card V ≤ Fintype.card W)
    (f g : W → A) (same : ∀ S : Finset W, S.card = k → ∀ w ∈ U,
      ((S.image f).card ≤ w ↔ (S.image g).card ≤ w))
    (x y : W) : f x = f y ↔ g x = g y := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨T, ht, _, hc⟩ := exists_subsuperset_card_eq
    (subset_univ ({x, y} : Finset W)) (card_le_two.trans hn) (by simpa using hw)
  let e : V ≃ T := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hc])
  let ι : V → W := Subtype.val ∘ e
  have hι : Function.Injective ι := Subtype.val_injective.comp e.injective
  obtain ⟨f', ef, cf⟩ := representatives (f ∘ ι)
  obtain ⟨g', eg, cg⟩ := representatives (g ∘ ι)
  have rel := sep f' g' (by
    intro S hS w hw'
    rw [cf, cg, ← image_image (f := ι) (g := f), ← image_image (f := ι) (g := g)]
    exact same (S.image ι) ((card_image_of_injective _ hι).trans hS) w hw')
  have h := rel (e.symm ⟨x, ht (by simp)⟩) (e.symm ⟨y, ht (by simp)⟩)
  rw [ef, eg] at h
  simpa [ι] using h

end Restriction

section RequiredRanks

private theorem first_rank (sep : Separates V k U) (hn : 2 ≤ Fintype.card V)
    (hu : ∀ u ∈ U, 1 ≤ u ∧ u < k) : 1 ∈ U := by
  by_contra hmiss
  obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.mp hn
  let f : V → V := fun _ => x
  let g : V → V := fun z => if z = x then x else y
  have e := sep f g (by
    intro S _ w hw
    have hw' : 2 ≤ w := by
      have := (hu w hw).1
      have : w ≠ 1 := fun h => hmiss (h ▸ hw)
      omega
    have hf : S.image f ⊆ {x, y} := by simp [f, image_subset_iff]
    have hg : S.image g ⊆ {x, y} := by
      rw [image_subset_iff]
      intro z _
      simp [g, apply_ite]
    exact iff_of_true ((card_le_card hf).trans (card_le_two.trans hw'))
      ((card_le_card hg).trans (card_le_two.trans hw'))) x y
  exact hxy (by simpa [g, hxy.symm] using e.mp rfl)

private theorem last_rank (sep : Separates V k U) (hn : 2 ≤ Fintype.card V)
    (hu : ∀ u ∈ U, 1 ≤ u ∧ u < k) : k - 1 ∈ U := by
  by_contra hmiss
  obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.mp hn
  let g : V → V := fun z => if z = x then y else z
  have e := sep id g (by
    intro S hS w hw
    have := (hu w hw).2
    have : w ≠ k - 1 := fun h => hmiss (h ▸ hw)
    have hs : S ⊆ insert x (S.image g) := by
      intro z hz
      by_cases he : z = x
      · exact mem_insert.mpr (.inl he)
      · exact mem_insert.mpr (.inr (mem_image.mpr ⟨z, hz, ite_eq_right he⟩))
    have := (card_le_card hs).trans (card_insert_le _ _)
    rw [image_id]
    omega) x y
  exact hxy (e.mpr (by simp [g]))

omit [Fintype V] in
private theorem monochrome_iff {S : Finset V} {z : V} (hz : z ∈ S) (f : V → V) :
    (S.image f).card ≤ 1 ↔ ∀ i ∈ S, f i = f z := by
  rw [card_le_one]
  constructor
  · exact fun h i hi => h _ (mem_image_of_mem _ hi) _ (mem_image_of_mem _ hz)
  · intro h a ha b hb
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
    exact (h i hi).trans (h j hj).symm

private theorem second_rank (sep : Separates V k U) (hk : 3 ≤ k) (hn : k ≤ Fintype.card V)
    (hu : ∀ u ∈ U, 1 ≤ u ∧ u < k) : 2 ∈ U := by
  by_contra hmiss
  obtain ⟨x, y, z, hxy, hxz, hyz⟩ := Fintype.two_lt_card_iff.mp (hk.trans hn)
  let f : V → V := fun i => if i = x then x else if i = y then y else z
  let g : V → V := fun i => if i = x then x else if i = y then x else z
  have e := sep f g (by
    intro S hS w hw
    by_cases hw1 : w = 1
    · obtain ⟨i, hi, hix, hiy⟩ : ∃ i ∈ S, i ≠ x ∧ i ≠ y := by
        by_contra! h
        have hsub : S ⊆ {x, y} := by
          intro i hi
          simp only [mem_insert, mem_singleton]
          exact or_iff_not_imp_left.mpr (h i hi)
        have := (card_le_card hsub).trans card_le_two
        omega
      rw [hw1, monochrome_iff hi, monochrome_iff hi]
      simp [f, g, hix, hiy, ite_eq_iff, hxz, hyz]
    · have hw3 : 3 ≤ w := by
        have := (hu w hw).1
        have : w ≠ 2 := fun h => hmiss (h ▸ hw)
        omega
      have hf : S.image f ⊆ {x, y, z} := by
        rw [image_subset_iff]
        intro i _
        unfold f
        split_ifs <;> simp
      have hg : S.image g ⊆ {x, y, z} := by
        rw [image_subset_iff]
        intro i _
        unfold g
        split_ifs <;> simp
      exact iff_of_true ((card_le_card hf).trans (card_le_three.trans hw3))
        ((card_le_card hg).trans (card_le_three.trans hw3))) x y
  exact hxy (by simpa [f, hxy.symm] using e.mpr (by simp [g]))

end RequiredRanks

section Exchange

variable {a t h u : ℕ}

/-- Two parts of size `a` and `t` further parts of size `h`. -/
private abbrev Blocks (a t h : ℕ) := (Bool × Fin a) ⊕ (Fin t × Fin h)

private def paint (e : Equiv.Perm (Bool × Fin a)) : Blocks a t h → Bool ⊕ Fin t :=
  Sum.map (Prod.fst ∘ e) Prod.fst

private theorem paint_count (S : Finset (Blocks a t h)) (e : Equiv.Perm (Bool × Fin a)) :
    (S.image (paint e)).card =
      ((S.toLeft.image e).image Prod.fst).card + (S.toRight.image Prod.fst).card := by
  have hS : S.image (paint e) =
      ((S.toLeft.image e).image Prod.fst).disjSum (S.toRight.image Prod.fst) := by
    rw [image_image]
    ext x
    cases x <;> simp [mem_image, Sum.exists, paint]
  rw [hS, card_disjSum]

private theorem part_capacity {A : Type*} [DecidableEq A] (S : Finset (A × Fin h)) :
    S.card ≤ (S.image Prod.fst).card * h := by
  have hs : S ⊆ (S.image Prod.fst) ×ˢ univ := by
    intro x hx
    exact mem_product.mpr ⟨mem_image_of_mem _ hx, mem_univ _⟩
  simpa using card_le_card hs

/-- If a sample changes count, the smaller count uses just one of the
two distinguished parts. At most `u-1` other parts cannot fill the sample. -/
private theorem paint_imp (S : Finset (Blocks a t h)) (hS : S.card = k)
    (e e' : Equiv.Perm (Bool × Fin a)) (hcap : a + (u - 1) * h < k)
    {w : ℕ} (hw : w ≤ u ∨ t + 2 ≤ w) :
    (S.image (paint e)).card ≤ w → (S.image (paint e')).card ≤ w := by
  rw [paint_count, paint_count]
  intro hcount
  have hleft : ((S.toLeft.image e').image Prod.fst).card ≤ 2 := by
    simpa using card_le_univ ((S.toLeft.image e').image Prod.fst)
  rcases hw with hw | hw
  · by_cases he : S.toLeft = ∅
    · simpa [he] using hcount
    have hpos : 0 < ((S.toLeft.image e).image Prod.fst).card := by
      simpa [card_pos, nonempty_iff_ne_empty] using he
    by_contra hfail
    have hone : ((S.toLeft.image e).image Prod.fst).card = 1 := by omega
    have hright : (S.toRight.image Prod.fst).card ≤ u - 1 := by omega
    have hl := part_capacity (S.toLeft.image e)
    rw [card_image_of_injective _ e.injective, hone, one_mul] at hl
    have hr := (part_capacity S.toRight).trans (Nat.mul_le_mul_right h hright)
    have hs := Nat.add_le_add hl hr
    rw [card_toLeft_add_card_toRight, hS] at hs
    exact hcap.not_ge hs
  · have hright : (S.toRight.image Prod.fst).card ≤ t := by
      simpa using card_le_univ (S.toRight.image Prod.fst)
    omega

private theorem exchange_bound (sep : Separates V k U) (hn : 2 ≤ Fintype.card V)
    (ha : 2 ≤ a) (hcap : a + (u - 1) * h < k) (gap : ∀ w ∈ U, w ≤ u ∨ t + 2 ≤ w) :
    2 * a + t * h < Fintype.card V := by
  by_contra! hs
  have hsize : Fintype.card V ≤ Fintype.card (Blocks a t h) := by
    simpa [Blocks, Fintype.card_sum, Fintype.card_prod] using hs
  let p : Bool × Fin a := (false, ⟨0, by omega⟩)
  let q : Bool × Fin a := (true, ⟨0, by omega⟩)
  let r : Bool × Fin a := (false, ⟨1, by omega⟩)
  let e := Equiv.refl (Bool × Fin a)
  let e' := Equiv.swap p q
  have rel := restrict_pair sep hn hsize (paint e) (paint e')
    (fun S hS w hw =>
      ⟨paint_imp S hS e e' hcap (gap w hw), paint_imp S hS e' e hcap (gap w hw)⟩)
    (.inl p) (.inl r)
  have hchange : e' p = q := Equiv.swap_apply_left _ _
  have hfix : e' r = r := Equiv.swap_apply_of_ne_of_ne
    (by simp [r, p]) (by simp [r, q])
  have heq : (e' p).1 = (e' r).1 := Sum.inl.inj (rel.mp rfl)
  rw [hchange, hfix] at heq
  contradiction

end Exchange

/-- Every rank set separating partitions must pass both the size bound
and all the consecutive gap bounds. -/
theorem Separates.enough (sep : Separates V k U) (hk : 3 ≤ k) (hn : k ≤ Fintype.card V)
    (hu : ∀ u ∈ U, 1 ≤ u ∧ u < k) : Enough (Fintype.card V) k U := by
  have hn' : 2 ≤ Fintype.card V := by omega
  have hsize : 2 * k ≤ Fintype.card V + 1 := by
    -- No further parts are needed for the two-part obstruction.
    have := exchange_bound (a := k - 1) (u := 1) (h := 0) (t := 0)
      sep hn' (by omega) (by omega) (by intros; omega)
    omega
  refine ⟨first_rank sep hn' hu, second_rank sep hk hn hu, last_rank sep hn' hu, hsize, ?_⟩
  intro u v hgap hu2
  by_cases hv : v ≤ 2 * u
  · simpa [Nat.sub_eq_zero_of_le hv] using hsize
  let h := (k - 3) / (u - 1)
  let a := k - 1 - (u - 1) * h
  have hh : (u - 1) * h ≤ k - 3 := Nat.mul_div_le _ _
  have ha : 2 ≤ a := by unfold a; omega
  have hk' : a + (u - 1) * h + 1 = k := by unfold a; omega
  have hsep := exchange_bound (t := v - 2) sep hn' ha (show a + (u - 1) * h < k by omega)
    (by
      intro w hw
      have := hgap.2.2.2 w hw
      omega)
  calc
    2 * k + (v - 2 * u) * h =
        2 * (a + (u - 1) * h + 1) + (v - 2 * u) * h := by rw [hk']
    _ = 2 * a + (v - 2 * u + 2 * (u - 1)) * h + 2 := by ring
    _ = 2 * a + (v - 2) * h + 2 := by rw [show v - 2 * u + 2 * (u - 1) = v - 2 by omega]
    _ ≤ Fintype.card V + 1 := by omega

end MergeRanks
