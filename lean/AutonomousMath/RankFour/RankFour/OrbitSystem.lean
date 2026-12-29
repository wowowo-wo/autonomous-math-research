import RankFour.OrbitLower
import RankFour.OrbitWitness
import RankFour.CommonSigns

/-! Exact realization by signs and permutations within each block.
For simplicity we use every permutation as a conjugating letter. -/

namespace RankFour.Signed.Orbit

open Module Visible

variable {ι : Type} (b : ι → ℕ)

abbrev X := Σ i, Fin (b i)
abbrev P := ∀ i, Equiv.Perm (Fin (b i))
abbrev Letter := X b ⊕ P b
abbrev Eqn := X b ⊕ (X b × X b) ⊕ (P b × X b) ⊕ Unit

def z (x : X b) : FreeGroup (Letter b) := FreeGroup.of (.inl x)
def t (p : P b) : FreeGroup (Letter b) := FreeGroup.of (.inr p)

def word (L : List (X b)) : Eqn b → FreeGroup (Letter b)
  | .inl x => z b x * z b x
  | .inr (.inl (x,y)) => z b x * z b y * (z b y * z b x)⁻¹
  | .inr (.inr (.inl (p,x))) =>
      t b p * z b x * (z b (Equiv.sigmaCongrRight p x) * t b p)⁻¹
  | .inr (.inr (.inr _)) => (L.map (z b)).prod

def negative : Eqn b → Bool
  | .inr (.inr (.inr _)) => true
  | _ => false

variable (L : List (X b)) {K : Type} [Field K] {n : ℕ}

theorem check_words (w : Letter b → (End K (Fin n → K))ˣ) :
    let u := fun i => w (.inl i)
    let v := fun p => w (.inr p)
    (∀ r, (FreeGroup.lift w (word b L r)).val = if negative b r then -1 else 1) ↔
      (∀ i, u i * u i = 1) ∧ (∀ i j, u i * u j = u j * u i) ∧
      (∀ p i, v p * u i = u (Equiv.sigmaCongrRight p i) * v p) ∧
      (L.map u).prod = -1 := by
  have iff (r : Eqn b) :
      ((FreeGroup.lift w (word b L r)).val = if negative b r then -1 else 1) ↔
      (FreeGroup.lift w (word b L r) = if negative b r then -1 else 1) := by
    split <;> exact ⟨fun h => Units.ext h, fun h => congrArg Units.val h⟩
  refine (forall_congr' iff).trans ?_
  simp only [Sum.forall, Prod.forall, forall_const, word, negative, z, t,
    map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one, Bool.false_eq_true,
    ite_false, ite_true, map_list_prod, List.map_map, Function.comp_def]

/-- Additive closure after a single application of the odd binomial operations. -/
def sizes : AddSubmonoid ℕ :=
  AddSubmonoid.closure {n | ∃ i k, Odd k ∧ n = (b i).choose k}

variable (nd : L.Nodup) (full : ∀ x, x ∈ L)
include nd full

theorem lower [Fintype ι] (two : (2 : K) ≠ 0)
    (h : Solvable (word b L) (negative b) K n) : n ∈ sizes b := by
  obtain ⟨w,h⟩ := h
  obtain ⟨sq,comm,conj,last⟩ := (check_words b L w).mp h
  have a := orbit_lower b two (sizes b)
    (fun i k hk => AddSubmonoid.subset_closure ⟨i,k,hk,rfl⟩)
    L nd full (fun x => w (.inl x)) (fun p => w (.inr p)) sq comm conj last
  simpa using a

theorem generators (i : ι) : Common (word b L) (negative b) (b i) := by
  constructor
  · intro F _ _
    obtain ⟨u,v,_,_,h⟩ := orbit_witness b L nd full i F ⊤ (by simp) (by simp)
    exact ⟨Sum.elim u v,(check_words b L _).mpr h⟩
  · intro F _
    obtain ⟨u,v,hu,hv,h⟩ := orbit_witness b L nd full i F (unitary F (b i))
      (permRep_mem F) (flip_mem F)
    exact ⟨Sum.elim u v,by rintro (x|p); exact hu x; exact hv p,(check_words b L _).mpr h⟩

theorem upper (h : n ∈ sizes b) : Common (word b L) (negative b) n := by
  induction h using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i,k,hk,rfl⟩ := hx
    have hi := generators b L nd full i
    exact ⟨fun F _ two => (hi.1 F two).choose hk,fun F _ => (hi.2 F).choose hk⟩
  | zero => exact ⟨fun _ _ _ => Solvable.zero, fun _ _ => UnitarySolvable.zero⟩
  | add a c _ _ ha hc =>
    exact ⟨fun F _ two => (ha.1 F two).add (hc.1 F two),
      fun F _ => (ha.2 F).add (hc.2 F)⟩

end RankFour.Signed.Orbit
