import Rips.Full

namespace Rips
open Classical Finset
noncomputable section
variable {m : ℕ} {X : Type} (π : Fin m → X → X) (r : Fin m → ℝ) (t : ℝ)

def last : Option (Fin m) :=
  let A := univ.filter fun i => r i ≤ t
  if h : A.Nonempty then some (A.max' h) else none

theorem last_none : last r t = none ↔ ∀ i, t < r i := by
  unfold last
  dsimp only
  split
  · rename_i h
    obtain ⟨i,hi⟩ := h
    have e := (mem_filter.mp hi).2
    exact iff_of_false (by simp) fun f => (f i).not_ge e
  · rename_i h
    exact iff_of_true rfl fun i => lt_of_not_ge fun e =>
      h ⟨i,mem_filter.mpr ⟨mem_univ _,e⟩⟩

theorem last_some (i : Fin m) :
    last r t = some i ↔ r i ≤ t ∧ ∀ j, r j ≤ t → j ≤ i := by
  let A := univ.filter fun j => r j ≤ t
  have mem (j) : j ∈ A ↔ r j ≤ t := by simp [A]
  change (if h : A.Nonempty then some (A.max' h) else none) = some i ↔ _
  split
  · rename_i h
    have e := (mem _).mp (max'_mem A h)
    have l (j) (hj : r j ≤ t) := le_max' A j ((mem j).mpr hj)
    rw [Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨e,l⟩
    · exact fun ⟨hi,hi'⟩ => le_antisymm (hi' _ e) (l i hi)
  · rename_i h
    exact iff_of_false (by simp) fun e => h ⟨i,(mem _).mpr e.1⟩

def proj : X → X :=
  match last r t with
  | none => id
  | some i => π i

theorem proj_none (h : last r t = none) : proj π r t = id := by simp [proj,h]
theorem proj_some (i : Fin m) (h : last r t = some i) : proj π r t = π i := by simp [proj,h]

variable [Fintype X] [MetricSpace X]

def level : Finset (Finset X) :=
  match last r t with
  | none => start X
  | some i => active (π i) (r i)

theorem level_none (h : last r t = none) : level π r t = start X := by simp [level,h]
theorem level_some (i : Fin m) (h : last r t = some i) :
    level π r t = active (π i) (r i) := by simp [level,h]

def Hull : Finset (Finset X) :=
  univ.filter fun s => s.Nonempty ∧ s.image (proj π r t) ∈ level π r t

theorem mem_Hull (s : Finset X) :
    s ∈ Hull π r t ↔ s.Nonempty ∧ s.image (proj π r t) ∈ level π r t := by
  simp only [Hull,mem_filter,mem_univ,true_and]

end
end Rips
