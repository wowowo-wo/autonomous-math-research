import Multicoloring.MagicExtraction

namespace Multicoloring.Magic

open Module

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable {ι : Type} {U : ι → Set ι} {W : ι → Submodule K V} {d : ℕ}

/-- Choose a projection fixing the given subspace and killing the interference. -/
theorem projections (fit : Fits (Single U) d W) :
    ∃ P : ι → Module.End K V, (∀ i, LinearMap.range (P i) = W i) ∧
      (∀ i, P i * P i = P i) ∧ (∀ i j, j ∈ U i → P i * P j = 0) := by
  let N i := ⨆ j ∈ U i, W j
  have inv (i : ι) : ∃ g : (V ⧸ N i) →ₗ[K] W i,
      g.comp ((N i).mkQ.comp (W i).subtype) = LinearMap.id := by
    apply LinearMap.exists_leftInverse_of_injective
    refine LinearMap.ker_eq_bot'.mpr fun t ht => ?_
    exact Subtype.ext (Submodule.disjoint_def.mp (fit.2 i (U i) rfl) _ t.property
      ((Submodule.Quotient.mk_eq_zero _).mp ht))
  choose g hg using inv
  let P (i : ι) := (W i).subtype.comp ((g i).comp (N i).mkQ)
  have fix (i : ι) (a : V) (ha : a ∈ W i) : P i a = a :=
    congrArg Subtype.val (LinearMap.congr_fun (hg i) ⟨a,ha⟩)
  have mem (i : ι) (a : V) : P i a ∈ W i := Subtype.property (g i ((N i).mkQ a))
  refine ⟨P, ?_, fun i => LinearMap.ext fun a => fix i _ (mem i a), ?_⟩
  · intro i
    apply le_antisymm
    · rintro _ ⟨t,rfl⟩
      exact mem i t
    · exact fun a ha => ⟨a,fix i a ha⟩
  · intro i j hj
    apply LinearMap.ext
    intro a
    have h : P j a ∈ N i := (le_iSup_of_le j (le_iSup_of_le hj le_rfl) : W j ≤ N i) (mem j a)
    change (W i).subtype (g i ((N i).mkQ (P j a))) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr h, map_zero, map_zero]

variable [FiniteDimensional K V]

theorem saturate (p : Outcome → Module.End K V)
    (dim : finrank K V = 4 * d) (rank : ∀ i, finrank K (LinearMap.range (p i)) = d)
    (mul : ∀ i j, p i * p j = if i = j then p i else 0) : Partition p := by
  let C (i : Outcome) := (LinearMap.range (p i)).subtype
  let L := LinearMap.lsum K (fun i => ↥(LinearMap.range (p i))) K C
  have read (t : ∀ i, LinearMap.range (p i)) (i : Outcome) : p i (L t) = (t i).val := by
    change p i (∑ j, (t j).val) = _
    rw [map_sum, Finset.sum_eq_single i]
    · obtain ⟨a,ha⟩ := (t i).property
      rw [← ha]
      exact LinearMap.congr_fun (by simpa using mul i i : p i * p i = p i) a
    · intro j _ hj
      obtain ⟨a,ha⟩ := (t j).property
      rw [← ha]
      exact LinearMap.congr_fun (by simpa [Ne.symm hj] using mul i j : p i * p j = 0) a
    · simp
  have inj : Function.Injective L := by
    intro t s h
    funext i
    exact Subtype.ext (by rw [← read t i, h, read])
  have full : LinearMap.range L = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj inj, finrank_pi_fintype, dim]
    simp [rank, Outcome]
  refine ⟨?_, mul⟩
  apply LinearMap.ext
  intro a
  obtain ⟨t,rfl⟩ := LinearMap.range_eq_top.mp full a
  rw [LinearMap.sum_apply]
  simp only [read]
  rfl


abbrev Context := Bool × Fin 3
abbrev Vertex := Context × Outcome

/-- False denotes a row, true a column. The final column alone is odd. -/
def label (c : Context) (k : Fin 3) : Outcome → Bool :=
  if k = 0 then fst else if k = 1 then snd else
    if c = (true, 2) then oddParity else parity

def neighbors (a : Vertex) : Set Vertex :=
  {b | (a.1 = b.1 ∧ a.2 ≠ b.2) ∨
    (a.1.1 ≠ b.1.1 ∧ label a.1 b.1.2 a.2 ≠ label b.1 a.1.2 b.2)}

theorem symm {a b : Vertex} (h : b ∈ neighbors a) : a ∈ neighbors b := by
  rcases h with ⟨e,n⟩ | ⟨n,m⟩
  · exact Or.inl ⟨e.symm,n.symm⟩
  · exact Or.inr ⟨n.symm,m.symm⟩

theorem irrefl (a : Vertex) : a ∉ neighbors a := by simp [neighbors]

def row (P : Vertex → Module.End K V) (r : Fin 3) (i : Outcome) := P ((false,r),i)
def col (P : Vertex → Module.End K V) (r : Fin 3) (i : Outcome) := P ((true,r),i)

theorem array_of_projections (P : Vertex → Module.End K V)
    (dim : finrank K V = 4 * d) (rank : ∀ i, finrank K (LinearMap.range (P i)) = d)
    (idem : ∀ i, P i * P i = P i)
    (kill : ∀ i j, j ∈ neighbors i → P i * P j = 0) :
    ArrayFit (row P 0) (row P 1) (row P 2) (col P 0) (col P 1) (col P 2) := by
  have part (c : Context) : Partition (fun i => P (c,i)) := by
    apply saturate _ dim (fun i => rank (c,i))
    intro i j
    split
    · next e => subst j; exact idem _
    · next n => exact kill _ _ (Or.inl ⟨rfl,n⟩)
  have pair (i j : Fin 3) : Consistent (row P i) (col P j)
      (label (false,i) j) (label (true,j) i) := by
    intro a b n
    exact kill _ _ (Or.inr ⟨Bool.false_ne_true,n⟩)
  exact ⟨part (false,0), part (false,1), part (false,2),
    part (true,0), part (true,1), part (true,2),
    pair 0 0, pair 0 1, pair 0 2, pair 1 0, pair 1 1, pair 1 2,
    pair 2 0, pair 2 1, pair 2 2⟩

def base (i : Bool) : Vertex := ((false,0),(i,false))
def output (i : Bool) : Vertex := ((true,1),(false,i))

def Opposite (S : Vertex → Submodule K V) : Prop :=
  ∃ L : S (base false) ≃ₗ[K] S (base true), ∀ t : V,
    (t ∈ S (output false) ↔ ∃ a, t = a.val + (L a).val) ∧
    (t ∈ S (output true) ↔ ∃ a, t = a.val - (L a).val)

theorem extraction (two : (2 : K) ≠ 0) (dim : finrank K V = 4 * d)
    {S : Vertex → Submodule K V} (fit : Fits (Single neighbors) d S) :
    Opposite S := by
  obtain ⟨P, ranges, idem, kill⟩ := projections fit
  have rank (i : Vertex) : finrank K (LinearMap.range (P i)) = d := by
    rw [ranges, fit.1]
  have s := array_of_projections P dim rank idem kill
  rw [← funext ranges]
  exact s.graph two

end Multicoloring.Magic
