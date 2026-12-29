import ComponentCosts.Timed
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.DeriveFintype

/-! A star completion and two private witnesses for each message. -/
namespace ComponentCosts.Gadget
open scoped Classical
variable {ι X I K : Type} [Field K]

inductive Vertex (ι : Type)
  | hub | root | core (i : ι) | probe (i : ι) | side (i : ι)
  deriving DecidableEq, Fintype

open Vertex

noncomputable section

inductive Pair (ι : Type)
  | fan (v : {x : Vertex ι // x ≠ hub})
  | test (i : ι)
  | left (i : ι)
  | right (i : ι)
  deriving Fintype

def fst : Pair ι → Vertex ι
  | .fan _ => hub
  | .test _ => root
  | .left _ => root
  | .right i => side i

def snd : Pair ι → Vertex ι
  | .fan v => v.val
  | .test i => probe i
  | .left i => side i
  | .right i => core i

inductive Query (ι : Type)
  | single (x : Vertex ι)
  | paid (p : Pair ι)
  | base
  | ask (i : ι)
  | sides (s : Set ι)
  | full
  deriving Fintype

def knows (U : ι → Set ι) (i j : ι) := j ≠ i ∧ i ∉ U j

def baseSet : Set (Vertex ι) := {x | x = hub ∨ x = root ∨ ∃ i, x = core i}

def obs (U : ι → Set ι) : Query ι → Set (Vertex ι)
  | .single x => {x}
  | .paid p => {fst p, snd p}
  | .base => baseSet
  | .ask i => {x | x ∈ baseSet ∨ x = probe i ∨ ∃ j, knows U i j ∧ x = side j}
  | .sides s => baseSet ∪ {x | ∃ j ∈ s, x = side j}
  | .full => Set.univ

/-- Every nonempty subset of a one- or two-point query is observed.
Every other proper query contains the base, and any probe determines it. -/
private theorem classify (U : ι → Set ι) (i : Query ι) :
    (∀ S ⊆ obs U i, S.Nonempty → ∃ k, obs U k = S) ∨
    obs U i = Set.univ ∨
    (baseSet ⊆ obs U i ∧ ∀ a, probe a ∈ obs U i → i = .ask a) := by
  cases i with
  | single x =>
    left
    rintro S sub ⟨y,hy⟩
    have eq : y = x := sub hy
    subst y
    exact ⟨.single x, Set.Subset.antisymm (Set.singleton_subset_iff.mpr hy) sub⟩
  | paid p =>
    left
    rintro S sub ⟨z,hz⟩
    by_cases h : fst p ∈ S ∧ snd p ∈ S
    · exact ⟨.paid p, Set.Subset.antisymm (Set.pair_subset_iff.mpr h) sub⟩
    refine ⟨.single z, Set.Subset.antisymm (Set.singleton_subset_iff.mpr hz) ?_⟩
    intro x hx
    have a := sub hx
    have b := sub hz
    simp only [obs, Set.mem_insert_iff, Set.mem_singleton_iff] at a b
    change x = z
    rcases a with rfl | rfl <;> rcases b with rfl | rfl <;> first
      | rfl
      | exact (h ⟨hx,hz⟩).elim
      | exact (h ⟨hz,hx⟩).elim
  | full => exact Or.inr (Or.inl rfl)
  | base =>
    refine Or.inr (Or.inr ⟨Set.Subset.rfl, ?_⟩)
    intro a h
    simp [obs, baseSet] at h
  | ask i =>
    refine Or.inr (Or.inr ⟨fun _ h => Or.inl h, ?_⟩)
    intro a h
    have : a = i := by simpa [obs, baseSet] using h
    rw [this]
  | sides s =>
    refine Or.inr (Or.inr ⟨fun _ h => Or.inl h, ?_⟩)
    intro a h
    simp [obs, baseSet] at h

theorem obs_closed (U : ι → Set ι) (i j : Query ι)
    (h : (obs U i ∩ obs U j).Nonempty) : ∃ k, obs U k = obs U i ∩ obs U j := by
  by_cases eq : i = j
  · exact ⟨j, by simp [eq]⟩
  rcases classify U i with thin | full | ⟨bi,pi⟩
  · exact thin _ Set.inter_subset_left h
  · exact ⟨j, by rw [full, Set.univ_inter]⟩
  rcases classify U j with thin | full | ⟨bj,pj⟩
  · exact thin _ Set.inter_subset_right h
  · exact ⟨i, by rw [full, Set.inter_univ]⟩
  let S := obs U i ∩ obs U j
  refine ⟨.sides {a | side a ∈ S}, Set.Subset.antisymm ?_ ?_⟩
  · rintro x (hx | ⟨a,ha,rfl⟩)
    · exact ⟨bi hx,bj hx⟩
    · exact ha
  · intro x hx
    cases x with
    | hub => exact Or.inl (Or.inl rfl)
    | root => exact Or.inl (Or.inr (Or.inl rfl))
    | core a => exact Or.inl (Or.inr (Or.inr ⟨a,rfl⟩))
    | probe a => exact (eq ((pi a hx.1).trans (pj a hx.2).symm)).elim
    | side a => exact Or.inr ⟨a,hx,rfl⟩

def arrow (x y : Vertex ι) : Prop :=
  ∃ i : ι, (x = root ∨ x = core i) ∧ (y = probe i ∨ y = side i)

noncomputable def length (q : ℝ) (x y : Vertex ι) : ℝ :=
  if x = y then 0 else if x = hub ∨ y = hub then q * min q 2 else
    if arrow x y ∨ arrow y x then 1 else min q 2

variable [DecidableEq X]

def delta (x y : X) {d : ℕ} (w : Fin d → K) : X → Fin d → K :=
  Pi.single x w - Pi.single y w

def Test (R : I → Set X) (D : X → X → ℝ) (q : ℝ) (k : Type) [Field k] (d r : ℕ) : Prop :=
  ∃ (L : Type) (_ : Fintype L) (j : L → I) (s : L → ℝ) (v : L → X → Fin d → k),
    Fintype.card L ≤ r ∧ (∀ l, 0 ≤ s l) ∧
    (∀ l, ∀ P : Submodule k (X → Fin d → k),
      (∀ x ∈ R (j l), ∀ y ∈ R (j l), D x y ≤ s l → ∀ w : Fin d → k, delta x y w ∈ P) →
      v l ∈ P) ∧
    (∀ i, ∀ x ∈ R i, ∀ y ∈ R i, ∀ w : Fin d → k, ∀ P : Submodule k (X → Fin d → k),
      (∀ l, R (j l) ⊆ R i → s l ≤ q * D x y → v l ∈ P) → delta x y w ∈ P)

end

end ComponentCosts.Gadget
