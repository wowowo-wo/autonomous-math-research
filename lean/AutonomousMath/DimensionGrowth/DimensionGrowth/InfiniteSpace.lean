import DimensionGrowth.InfiniteHeight
import DimensionGrowth.Density
import DimensionGrowth.Balls
import Mathlib.Data.List.OfFn

/-! Sharpness at the countable supremum of the finite power tower. -/

namespace DimensionGrowth

open Cardinal

universe u

abbrev Full (A : Type u) := WordSpace (fun _ => A)

theorem word_card (A : Type u) [Infinite A] : #(Full A) = #A := by
  apply le_antisymm
  · let f : Full A → List A := fun x => List.ofFn x.2
    apply (Cardinal.mk_le_of_injective (f := f) ?_).trans (mk_list_eq_mk A).le
    rintro ⟨i,x⟩ ⟨j,y⟩ e
    change List.ofFn x = List.ofFn y at e
    have h : i = j := by simpa using congrArg List.length e
    subst j
    have : x = y := List.ofFn_injective e
    rw [this]
  · let g : A → Full A := fun x => ⟨0,fun _ => x⟩
    apply Cardinal.mk_le_of_injective (f := g)
    intro x y e
    exact congrArg (fun z : Full A => z.2 ⟨0,by omega⟩) e

theorem word_obstruction {A C : Type u} [LinearOrder A] [Infinite C]
    (h : ∀ k : ℕ, iterPow (#C) k < #A) (D : ℝ) (c : Full A → C) :
    ¬ BoundedColoring 1 D c := by
  intro bounded
  obtain ⟨k,hk⟩ := exists_nat_gt D
  let incl : Word A (k+1) → Full A := fun x => ⟨k,x⟩
  obtain ⟨x,z,path,far⟩ := infinite_obstruction k (h k) (c ∘ incl)
  have runs {l : ℕ} {u v : Word A (k+1)} (p : Run (c ∘ incl) l u v) :
      Relation.ReflTransGen (fun a b => dist a b ≤ (1 : ℝ) ∧ c a = c b) (incl u) (incl v) := by
    induction p with
    | nil => exact .refl
    | cons hs hc _ ih =>
      apply Relation.ReflTransGen.head _ ih
      refine ⟨?_,hc⟩
      obtain ⟨s,_,rfl,rfl⟩ := hs
      change (length (A := fun _ => A) _ _ : ℝ) ≤ 1
      simp only [incl,in_block]
      exact_mod_cast step_le s
  have d := bounded _ _ (runs path)
  change (length (A := fun _ => A) ⟨k,x⟩ ⟨k,z⟩ : ℝ) ≤ D at d
  rw [in_block,far] at d
  have : k+1 < k := by exact_mod_cast d.trans_lt hk
  omega

/-- A uniformly discrete space of the threshold density. The space even
admits covers with linear local multiplicity and linear diameter bounds. -/
theorem density_lower (κ : Cardinal.{u}) (hk : ℵ₀ ≤ κ) :
    ∃ (X : Type u) (_ : MetricSpace X),
      #X = (⨆ n : ℕ, iterPow κ n) ∧
      (∀ x y : X, dist x y < 1 → x = y) ∧
      (∀ Z : Set X, Dense Z → Z = Set.univ) ∧
      WeakParacompact X ∧
      (∀ s : ℝ, 0 < s → ∃ (I : Type u) (C : I → Set X),
        SparseCover C s (4*s) (2*⌊s⌋₊+1)) ∧
      ∀ (D : ℝ) (c : X → κ.out), ¬ BoundedColoring 1 D c := by
  classical
  let θ : Cardinal.{u} := ⨆ n : ℕ, iterPow κ n
  have le (n : ℕ) : iterPow κ n ≤ θ :=
    le_ciSup (f := iterPow κ) Cardinal.bddAbove_of_small n
  let A := θ.out
  have cardA : #A = θ := mk_out θ
  let : Infinite A := aleph0_le_mk_iff.mp (by rw [cardA]; exact hk.trans (le 0))
  let : LinearOrder A := linearOrderOfSTO WellOrderingRel
  let : Infinite κ.out := aleph0_le_mk_iff.mp (by rw [mk_out]; exact hk)
  refine ⟨Full A,inferInstance,(word_card A).trans cardA,integer_separation,?_,?_,?_,?_⟩
  · intro Z hZ
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨y,hy,lt⟩ := hZ.exists_dist_lt x (zero_lt_one : (0 : ℝ) < 1)
    rw [integer_separation _ _ lt]
    exact hy
  · intro s hs
    obtain ⟨I,C,cov,diam,mult⟩ := sparse_words (fun _ => A) s hs.le
    exact ⟨I,C,4*s,cov,diam,fun x => (mult x).1⟩
  · exact fun s hs => sparse_words (fun _ => A) s hs.le
  · intro D c
    refine word_obstruction ?_ D c
    intro k
    rw [mk_out,cardA]
    exact (Cardinal.cantor (iterPow κ k)).trans_le (le (k+1))

end DimensionGrowth
