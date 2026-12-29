import Recover.ScalePad

/-! # The padded family preserves small certificates and independent tests -/

namespace Recover.Grid
open Point Body Finset

variable {h f p m : ℕ}

theorem padded_bound (m : ℕ) (u : Secret h f p) (x y : Padded h f p m) :
    padded m u x y ≤ 6 := by
  have center (x : Label h f p) : d u x (.inl Point.center) ≤ 3 := by
    rcases x with x | ⟨b,v⟩
    · cases x <;> norm_num [d, raw, base]
    · cases v <;> norm_num [d, raw, spoke, radius]
  have limit (i : Option (Fin m)) : (arm i : ℝ) ≤ 3 := by cases i <;> norm_num [arm]
  rcases x with x | i <;> rcases y with y | j <;> simp only [padded]
  · exact diameter _ _ _
  · linarith [center x, limit j]
  · linarith [center y, limit i]
  · split <;> norm_num

theorem padded_diameter (m : ℕ) (hf : 2 ≤ f) (u : Secret h f p) :
    ∃ x y, padded m u x y = 6 := by
  refine ⟨.inl (.inr (⟨0,by omega⟩,anchor)), .inl (.inr (⟨1,hf⟩,anchor)), ?_⟩
  norm_num [padded,d,raw,blocks,radius]

theorem padded_spectrum (m : ℕ) (u : Secret h f p) {x y : Padded h f p m} (he : x ≠ y) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 6 ∧ padded m u x y = k := by
  have hnat : ∃ k : ℕ, padded m u x y = k := by
    rcases x with x | i <;> rcases y with y | j <;> simp only [padded]
    · exact ⟨raw u x y, rfl⟩
    · exact ⟨raw u x (.inl center) + arm j, (Nat.cast_add _ _).symm⟩
    · exact ⟨raw u y (.inl center) + arm i, (Nat.cast_add _ _).symm⟩
    · split
      · exact ⟨0, by simp⟩
      · exact ⟨2, by norm_num⟩
  obtain ⟨k,eq⟩ := hnat
  have lo := (padded_metric m u).pos he
  have hi := padded_bound m u x y
  rw [eq] at lo hi
  exact ⟨k, Nat.cast_pos.mp lo, by exact_mod_cast hi, eq⟩

theorem padded_gap : UnitGap (padded (h := h) (f := f) (p := p) m) := by
  intro u v i he _
  obtain ⟨x,y,sep⟩ := separated (show u ≠ v from fun eq => he (congrFun eq i))
  exact ⟨.inl x, .inl y, sep⟩

theorem padded_test : OneTest (padded (h := h) (f := f) (p := p) m) := by
  have same (x : Label h f p) (u v : Secret h f p) :
      d u x (.inl center) = d v x (.inl center) := by
    cases x <;> rfl
  rintro (x|i) (y|j)
  · exact test x y
  · exact .inl fun u v => by simp only [padded, same x u v]
  · exact .inl fun u v => by simp only [padded, same y u v]
  · exact .inl fun _ _ => rfl

private abbrev Pairs (h f p m : ℕ) := Finset (Padded h f p m × Padded h f p m)

private def original (m : ℕ) (u : Secret h f p) : Pairs h f p m :=
  (queries u).image fun t => (.inl t.1, .inl t.2)

private def external (h f p m : ℕ) : Pairs h f p m :=
  (univ : Finset (Option (Fin m) × Option (Fin m))).image fun t => (.inr t.1, .inr t.2)

private def joins (h f p m : ℕ) : Pairs h f p m :=
  (univ.image fun x => (.inl x, .inr none)) ∪
    (univ.image fun i => (.inl (.inl center), .inr (some i)))

/-- Measure all pairs among new vertices, the hub against every original
label, and every new leaf against the center. -/
def extended (m : ℕ) (u : Secret h f p) : Pairs h f p m :=
  (original m u ∪ external h f p m) ∪
    (joins h f p m ∪ (joins h f p m).image Prod.swap)

theorem extended_card (m : ℕ) (u : Secret h f p) :
    (extended m u).card ≤ (queries u).card + 2 * Fintype.card (Padded h f p m) +
      2 * m + m * m := by
  have a : (original m u).card ≤ (queries u).card := card_image_le
  have b : (external h f p m).card ≤ m * m + 2 * m + 1 := by
    unfold external
    apply card_image_le.trans
    rw [card_univ, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
    exact le_of_eq (by ring)
  have c : (joins h f p m).card ≤ Fintype.card (Label h f p) + m := by
    unfold joins
    refine (card_union_le _ _).trans ?_
    exact Nat.add_le_add (card_image_le.trans (by rw [card_univ]))
      (card_image_le.trans (by rw [card_univ, Fintype.card_fin]))
  unfold extended
  refine (card_union_le _ _).trans ((Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add a b))
    ((card_union_le _ _).trans (Nat.add_le_add c (card_image_le.trans c)))).trans ?_)
  rw [padded_card]
  omega

theorem extended_symmetric (m : ℕ) (u : Secret h f p) : Symmetric (extended m u) := by
  intro x y pair
  rw [extended, mem_union, mem_union, mem_union] at pair ⊢
  rcases pair with (a|b)|(c|e)
  · obtain ⟨⟨x,y⟩,hxy,eq⟩ := mem_image.mp a
    exact .inl (.inl (mem_image.mpr ⟨(y,x),symmetric u x y hxy,congrArg Prod.swap eq⟩))
  · obtain ⟨⟨i,j⟩,_,eq⟩ := mem_image.mp b
    exact .inl (.inr (mem_image.mpr ⟨(j,i),mem_univ _,congrArg Prod.swap eq⟩))
  · exact .inr (.inr (mem_image.mpr ⟨(x,y),c,rfl⟩))
  · obtain ⟨p,hp,eq⟩ := mem_image.mp e
    exact .inr (.inl ((show p = (y,x) from congrArg Prod.swap eq) ▸ hp))

theorem extended_cert (m : ℕ) (u : Secret h f p) :
    Cert (padded m u) (extended m u) := by
  intro e he ha
  let old : Table (Label h f p) := fun x y => e (.inl x) (.inl y)
  have met : Metric old := {
    diag := fun _ => he.diag _
    symm := fun _ _ => he.symm _ _
    pos := fun h => he.pos (fun eq => h (Sum.inl.inj eq))
    tri := fun _ _ _ => he.tri _ _ _ }
  have eq : old = d u := by
    apply cert u old met
    intro q hq
    exact ha _ (mem_union_left _ (mem_union_left _ (mem_image_of_mem _ hq)))
  have base (x y : Label h f p) : e (.inl x) (.inl y) = d u x y :=
    congrFun (congrFun eq x) y
  have add (i j : Option (Fin m)) :
      e (.inr i) (.inr j) = padded m u (.inr i) (.inr j) :=
    ha _ (mem_union_left _ (mem_union_right _
      (mem_image_of_mem _ (mem_univ (i,j)))))
  have joint (x : Label h f p) (i : Option (Fin m))
      (mem : (Sum.inl x, Sum.inr i) ∈ joins h f p m) :
      e (.inl x) (.inr i) = d u x (.inl center) + arm i :=
    ha _ (mem_union_right _ (mem_union_left _ mem))
  have hub (x : Label h f p) : e (.inl x) (.inr none) = d u x (.inl center) + 3 := by
    simpa [arm] using joint x none (mem_union_left _ (mem_image_of_mem _ (mem_univ x)))
  have cross (x : Label h f p) (i : Option (Fin m)) :
      e (.inl x) (.inr i) = padded m u (.inl x) (.inr i) := by
    cases i with
    | none => simpa [padded,arm] using hub x
    | some i =>
      have leaf : e (.inl (.inl center)) (.inr (some i)) = 1 := by
        simpa [arm, (metric u).diag] using joint (.inl center) (some i)
          (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))
      have gap : e (.inr (some i)) (.inr none) = 2 := by
        simpa [padded] using add (some i) none
      have upper := he.tri (.inl x) (.inl (.inl center)) (.inr (some i))
      have lower := he.tri (.inl x) (.inr (some i)) (.inr none)
      rw [base,leaf] at upper
      rw [hub,gap] at lower
      simp only [padded, arm, Nat.cast_one]
      linarith only [upper, lower]
  funext x y
  rcases x with x|i <;> rcases y with y|j
  · exact base x y
  · exact cross x j
  · rw [he.symm, cross, (padded_metric m u).symm]
  · exact add i j

theorem Dimensions.padded_size {n K S : ℕ} (dim : Dimensions n K S h f p m) :
    Fintype.card (Padded h f p m) = n := (padded_card _ _ _ _).trans dim.size

theorem Dimensions.cert_bound {n K S : ℕ} (dim : Dimensions n K S h f p m)
    (u : Secret h f p) : (extended m u).card ≤ S := by
  apply (extended_card m u).trans
  rw [dim.padded_size]
  have := card_queries (le_trans (by decide : 1 ≤ 2) dim.choices) u
  have := dim.certificates
  omega

end Recover.Grid
