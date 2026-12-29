import DimensionGrowth.Height
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace DimensionGrowth

/-- We diagonalize over both the palette size and component diameter. -/
def letters (k : ℕ) := tower (Fintype.card (Fin (k+1) × Set (Fin (k+1)))) k + 1
abbrev Alphabet (k : ℕ) := Fin (letters k)
universe u

abbrev Piece (A : ℕ → Type u) (k : ℕ) := Word (A k) (k+1)
def WordSpace (A : ℕ → Type u) := Σ k : ℕ, Piece A k
abbrev Block := Piece Alphabet
abbrev Space := WordSpace Alphabet

section
variable {A : ℕ → Type u}

noncomputable def length (x y : WordSpace A) : ℕ :=
  if e : x.1 = y.1 then gap (e ▸ x.2 : Piece A y.1) y.2 else x.1 + y.1 + 2

@[simp] theorem in_block {k : ℕ} (x y : Piece A k) :
    length (A := A) ⟨k,x⟩ ⟨k,y⟩ = gap x y := by simp [length]

theorem across {k j : ℕ} (x : Piece A k) (y : Piece A j) (h : k ≠ j) :
    length (A := A) ⟨k,x⟩ ⟨j,y⟩ = k+j+2 := by simp [length,h]

theorem swap (x y : WordSpace A) : length x y = length y x := by
  obtain ⟨k,x⟩ := x
  obtain ⟨j,y⟩ := y
  by_cases h : k = j
  · subst j
    rw [in_block,in_block,gap_symm]
  · rw [across (A := A) x y h,across (A := A) y x (Ne.symm h),add_comm k j]

theorem triangle (x y z : WordSpace A) : length x z ≤ length x y + length y z := by
  obtain ⟨k,x⟩ := x
  obtain ⟨j,y⟩ := y
  obtain ⟨i,z⟩ := z
  by_cases h : k = j
  · subst j
    by_cases e : k = i
    · subst i
      simp only [in_block]
      exact gap_triangle _ _ _
    · rw [across (A := A) x z e,across (A := A) y z e]
      omega
  · by_cases e : j = i
    · subst i
      rw [across (A := A) x z h,across (A := A) x y h]
      omega
    · rw [across (A := A) x y h,across (A := A) y z e]
      by_cases f : k = i
      · subst i
        rw [in_block]
        have := gap_le.mpr (Near.full x z)
        omega
      · rw [across (A := A) x z f]
        omega

noncomputable instance : MetricSpace (WordSpace A) where
  dist x y := (length x y : ℝ)
  dist_self x := by
    obtain ⟨k,x⟩ := x
    simp [gap_self]
  dist_comm x y := by rw [swap]
  dist_triangle x y z := by exact_mod_cast triangle x y z
  eq_of_dist_eq_zero := by
    rintro ⟨k,x⟩ ⟨j,y⟩ h
    have hz : length (A := A) ⟨k,x⟩ ⟨j,y⟩ = 0 := by exact_mod_cast h
    by_cases e : k = j
    · subst j
      rw [in_block] at hz
      rw [(gap_le.mp hz.le).eq]
    · rw [across (A := A) x y e] at hz
      omega

theorem integer_separation (x y : WordSpace A) (h : dist x y < 1) : x = y := by
  have lt : length x y < 1 := by
    change (length x y : ℝ) < 1 at h
    exact_mod_cast h
  apply dist_eq_zero.mp
  change (length x y : ℝ) = 0
  exact_mod_cast (show length x y = 0 by omega)

end

theorem finiteBalls (x : Space) (r : ℝ) : (Metric.closedBall x r).Finite := by
  obtain ⟨k,x⟩ := x
  obtain ⟨N,hN⟩ := exists_nat_gt r
  let B := Σ i : Fin (N+k+1), Block i.val
  let f : B → Space := fun y => ⟨y.1.val,y.2⟩
  apply (Set.finite_range f).subset
  rintro ⟨j,y⟩ hy
  have lt : length (A := Alphabet) ⟨j,y⟩ ⟨k,x⟩ < N := by
    have a : (length (A := Alphabet) ⟨j,y⟩ ⟨k,x⟩ : ℝ) ≤ r := hy
    exact_mod_cast a.trans_lt hN
  have hj : j < N+k+1 := by
    by_cases h : j = k
    · omega
    · rw [across (A := Alphabet) y x h] at lt
      omega
  exact ⟨⟨⟨j,hj⟩,y⟩,rfl⟩

def BoundedColoring {S : Type*} [MetricSpace S] {C : Type*} (r D : ℝ) (c : S → C) : Prop :=
  ∀ x y, Relation.ReflTransGen (fun u v => dist u v ≤ r ∧ c u = c v) x y → dist x y ≤ D

theorem noFiniteColor (q : ℕ) (D : ℝ) (c : Space → Fin q) :
    ¬ BoundedColoring 1 D c := by
  intro b
  obtain ⟨N,hN⟩ := exists_nat_gt D
  let k := N+q
  let incl : Block k → Space := fun x => ⟨k,x⟩
  let f : Block k → Fin (k+1) := fun x => Fin.castLE (by unfold k; omega) (c (incl x))
  have big : tower (Fintype.card (Fin (k+1) × Set (Fin (k+1)))) k <
      Fintype.card (Alphabet k) := by simp [Alphabet,letters]
  obtain ⟨x,z,t,far⟩ := obstruction k big f
  have runs {l : ℕ} {u v : Block k} (p : Run f l u v) :
      Relation.ReflTransGen (fun a b => dist a b ≤ (1 : ℝ) ∧ c a = c b) (incl u) (incl v) := by
    induction p with
    | nil => exact .refl
    | cons hs hc _ ih =>
      apply Relation.ReflTransGen.head _ ih
      constructor
      · obtain ⟨s,_,rfl,rfl⟩ := hs
        change (length (A := Alphabet) _ _ : ℝ) ≤ 1
        simp only [incl,in_block]
        exact_mod_cast step_le s
      · exact Fin.ext (congrArg (fun i : Fin (k+1) => i.val) hc)
  have d := b _ _ (runs t)
  change (length (A := Alphabet) ⟨k,x⟩ ⟨k,z⟩ : ℝ) ≤ D at d
  rw [in_block,far] at d
  have : k+1 < N := by exact_mod_cast d.trans_lt hN
  unfold k at this
  omega

end DimensionGrowth
