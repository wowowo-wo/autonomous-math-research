import RankFour.OrbitSystem

/-! Classification for the signed-word construction only.
A single graph realizes the prescribed dimensions in every admissible model. -/

namespace RankFour.Signed

open Visible

def ClosedOdd (S : AddSubmonoid ℕ) : Prop :=
  ∀ d ∈ S, ∀ k, Odd k → d.choose k ∈ S

def UniformSizes {α β : Type} (W : β → FreeGroup α) (neg : β → Bool)
    (S : AddSubmonoid ℕ) : Prop :=
  (∀ (K : Type) [Field K], (2 : K) ≠ 0 → ∀ d, Solvable W neg K d ↔ d ∈ S) ∧
    ∀ (K : Type) [RCLike K], ∀ d, UnitarySolvable W neg K d ↔ d ∈ S

variable {α β : Type} {W : β → FreeGroup α} {neg : β → Bool} {S : AddSubmonoid ℕ}

theorem necessary {F : Type} [Field F] (h : ∀ d, Solvable W neg F d ↔ d ∈ S) :
    ClosedOdd S :=
  fun d hd _ hk => (h _).mp (((h d).mpr hd).choose hk)

theorem unitary_necessary {F : Type} [RCLike F]
    (h : ∀ d, UnitarySolvable W neg F d ↔ d ∈ S) : ClosedOdd S :=
  fun d hd _ hk => (h _).mp (((h d).mpr hd).choose hk)

namespace Orbit

variable {ι : Type} [Fintype ι] (b : ι → ℕ)

noncomputable def listing : List (X b) := Finset.univ.toList

theorem uniform : UniformSizes (word b (listing b)) (negative b) (sizes b) := by
  have nd : (listing b).Nodup := Finset.nodup_toList _
  have full : ∀ i, i ∈ listing b := fun i => Finset.mem_toList.mpr (Finset.mem_univ i)
  constructor
  · intro K _ two n
    exact ⟨lower b _ nd full two,fun h => (upper b _ nd full h).1 K two⟩
  · intro K _ n
    refine ⟨?_,fun h => (upper b _ nd full h).2 K⟩
    rintro ⟨v,_,eq⟩
    exact lower b _ nd full (K := K) (by norm_num) ⟨v,eq⟩

theorem closed : ClosedOdd (sizes b) := necessary ((uniform b).1 ℚ (by norm_num))

omit [Fintype ι] in
theorem least (h : ClosedOdd S) (hb : ∀ i, b i ∈ S) : sizes b ≤ S := by
  apply AddSubmonoid.closure_le.mpr
  rintro _ ⟨i,k,hk,rfl⟩
  exact h _ (hb i) k hk

omit [Fintype ι] in
theorem contains (i : ι) : b i ∈ sizes b :=
  AddSubmonoid.subset_closure ⟨i,1,odd_one,(Nat.choose_one_right _).symm⟩

end Orbit

theorem ClosedOdd.generators (h : ClosedOdd S) :
    ∃ (ι : Type) (_ : Fintype ι) (b : ι → ℕ), Orbit.sizes b = S := by
  obtain ⟨s,eq,fs⟩ := S.fg_iff.mp (Nat.addSubmonoid_fg S)
  refine ⟨s, fs.fintype, fun i => i.val, le_antisymm (Orbit.least _ h ?_) ?_⟩
  · intro i
    rw [← eq]
    exact AddSubmonoid.subset_closure i.property
  · rw [← eq]
    exact AddSubmonoid.closure_le.mpr (fun n hn => Orbit.contains (fun i : s => i.val) ⟨n,hn⟩)

/-- A monoid arises from finite signed equations uniformly over all models
if and only if it is closed under the odd binomial operations. -/
theorem classification (S : AddSubmonoid ℕ) :
    ClosedOdd S ↔ ∃ (X Y : Type) (_ : Finite X) (_ : Finite Y)
      (W : Y → FreeGroup X) (neg : Y → Bool), UniformSizes W neg S := by
  classical
  constructor
  · intro h
    obtain ⟨ι,fi,b,rfl⟩ := h.generators
    exact ⟨Orbit.Letter b, Orbit.Eqn b, inferInstance, inferInstance,
      _, _, Orbit.uniform b⟩
  · rintro ⟨X,Y,fx,fy,W,neg,h⟩
    exact necessary (h.1 ℚ (by norm_num))

end RankFour.Signed
