import Multicoloring.WireProjective

/-! Multicolorings give simultaneous coordinate witnesses. -/

namespace Multicoloring.Kneser

open Module Wiring
open scoped InnerProductSpace

def Palette {ι : Type} (U : ι → Set ι) (d n : ℕ) : Prop :=
  ∃ A : ι → Finset (Fin n), (∀ i, (A i).card = d) ∧
    ∀ i j, j ∈ U i → Disjoint (A i) (A j)

namespace Palette

variable {ι : Type} {U : ι → Set ι} {d r n m : ℕ}

theorem reindex {X : Type} [Fintype X] (e : X ≃ Fin n) (A : ι → Finset X)
    (hd : ∀ i, (A i).card = d) (dis : ∀ i j, j ∈ U i → Disjoint (A i) (A j)) :
    Palette U d n :=
  ⟨fun i => (A i).map e.toEmbedding,fun i => by simpa using hd i,
    fun i j h => (Finset.disjoint_map _).mpr (dis i j h)⟩

theorem add (a : Palette U d n) (b : Palette U r m) : Palette U (d+r) (n+m) := by
  obtain ⟨A,ha,da⟩ := a
  obtain ⟨B,hb,db⟩ := b
  apply reindex finSumFinEquiv (fun i => (A i).disjSum (B i))
  · simp [ha,hb]
  · intro i j hij
    apply Finset.disjoint_left.mpr
    rintro (x|x) hx hy
    · exact Finset.disjoint_left.mp (da i j hij) (by simpa using hx : x ∈ A i)
        (by simpa using hy)
    · exact Finset.disjoint_left.mp (db i j hij) (by simpa using hx : x ∈ B i)
        (by simpa using hy)

theorem mono (a : Palette U d n) (h : n ≤ m) : Palette U d m := by
  obtain ⟨A,ha,da⟩ := a
  let e : Fin n ↪ Fin m := Fin.castLEEmb h
  exact ⟨fun i => (A i).map e, by simp [ha],
    fun i j h => (Finset.disjoint_map _).mpr (da i j h)⟩

theorem zero : Palette U 0 0 := ⟨fun _ => ∅,by simp,by simp⟩

theorem copies (a : Palette U d n) (k : ℕ) : Palette U (k*d) (k*n) := by
  induction k with
  | zero => simpa using (zero (U := U))
  | succ k ih => rw [Nat.succ_mul, Nat.succ_mul]; exact ih.add a

private noncomputable def coord (K : Type) [Field K] (A : Finset (Fin n)) : Submodule K (Fin n → K) :=
  Submodule.span K (Set.range ((Pi.basisFun K (Fin n)) ∘ (fun x : A => x.val)))

private theorem dim (K : Type) [Field K] (A : Finset (Fin n)) :
    finrank K (coord K A) = A.card := by
  rw [coord,finrank_span_eq_card ((Pi.basisFun K (Fin n)).linearIndependent.comp
    (fun x : A => x.val) Subtype.val_injective),Fintype.card_coe]

private theorem vanish {K : Type} [Field K] (A : Finset (Fin n)) {t : Fin n} (ht : t ∉ A) :
    coord K A ≤ LinearMap.ker (LinearMap.proj t) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  change (Pi.basisFun K (Fin n)) i.val t = 0
  rw [Pi.basisFun_apply, Pi.single_eq_of_ne (show t ≠ i.val from fun e => ht (e ▸ i.property))]

theorem block [Finite ι] (a : Palette U d n) (K : Type) [Field K] : BlockFit K U d n := by
  obtain ⟨A,ha,da⟩ := a
  apply blockFit_iff.mpr
  refine ⟨fun i => coord K (A i),fun i => (dim _ _).trans (ha i),?_⟩
  intro i T hT
  change T = U i at hT
  subst T
  apply Submodule.disjoint_def.mpr
  intro x hx hx'
  funext t
  by_cases ht : t ∈ A i
  · have le : (⨆ j ∈ U i, coord K (A j)) ≤ LinearMap.ker (LinearMap.proj t) :=
      iSup₂_le fun j h => vanish _ (Finset.disjoint_left.mp (da i j h) ht)
    exact le hx'
  · exact vanish _ ht hx

theorem ortho (a : Palette U d n) (K : Type) [RCLike K] : Ortho K U d n := by
  obtain ⟨A,ha,da⟩ := a
  let e := Signed.euclid K n
  refine ⟨EuclideanSpace K (Fin n), inferInstance, inferInstance, inferInstance,
    fun i => (coord K (A i)).map e.toLinearMap, by simp, ?_, ?_⟩
  · intro i
    rw [LinearEquiv.finrank_map_eq, dim, ha]
  · rintro i j hij _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    apply Finset.sum_eq_zero
    intro t _
    change y t * star (x t) = 0
    by_cases ht : t ∈ A i
    · have h : y t = 0 := vanish _ (Finset.disjoint_left.mp (da i j hij) ht) hy
      rw [h, zero_mul]
    · have h : x t = 0 := vanish _ ht hx
      rw [h, star_zero, mul_zero]

end Palette

end Multicoloring.Kneser
