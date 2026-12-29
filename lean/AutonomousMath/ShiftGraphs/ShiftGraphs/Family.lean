import ShiftGraphs.Finite
import ShiftGraphs.Log

/-! # Families with growing window lengths -/
namespace ShiftGraphs

structure Base where
  A : Type
  finite : Finite A
  order : LinearOrder A
  D : A → A → Prop
  serial : Serial D
  n : ℕ
attribute [local instance] Base.finite Base.order

variable {X : ℕ → Base}

def Growing (X : ℕ → Base) : Prop :=
  ∀ m : ℕ, ∃ I, ∀ i, I ≤ i → m ≤ (X i).n

def AsdimLE (X : ℕ → Base) (d : ℕ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ C, ∀ i, Colors (X i).D (X i).n r C (d+1)

def AtEachScale (X : ℕ → Base) : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ q C, ∀ i, Colors (X i).D (X i).n r C q

/-- For each fixed gap and every integer s > 0, the iterated logarithm of its
chromatic number is eventually at most the window length divided by s. -/
def Sublinear (X : ℕ → Base) : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∀ s : ℕ, 1 ≤ s → ∃ I, ∀ i, I ≤ i →
    Proper (X i).D j (tower ((X i).n / s))

theorem at_each_scale {d} (h : AsdimLE X d) : AtEachScale X := by
  intro r hr
  obtain ⟨C, g⟩ := h r hr
  exact ⟨d+1, C, g⟩

theorem tail_two {r : ℕ} (I C : ℕ)
    (h : ∀ i, I ≤ i → Colors (X i).D (X i).n r C 2) :
    ∃ C, ∀ i, Colors (X i).D (X i).n r C 2 := by
  classical
  choose E e using fun i => finite_components (X i).D (X i).n r
  refine ⟨max C ((Finset.range I).sup E), fun i => ?_⟩
  rcases lt_or_ge i I with l|l
  · exact (e i).diameter (le_max_of_le_right
      (Finset.le_sup (f := E) (Finset.mem_range.mpr l)))
  · exact (h i l).diameter (le_max_left _ _)

theorem all_gaps (h : Sublinear X) (b : ℕ) (s : ℕ) (hs : 1 ≤ s) :
    ∃ I, ∀ i, I ≤ i → ∀ j : ℕ, 1 ≤ j → j ≤ b →
      Proper (X i).D j (tower ((X i).n / s)) := by
  induction b with
  | zero => exact ⟨0, fun _ _ _ l u => by omega⟩
  | succ b ih =>
    obtain ⟨I, e⟩ := ih
    obtain ⟨J, f⟩ := h (b+1) (by omega) s hs
    refine ⟨max I J, fun i hi j l u => ?_⟩
    by_cases le : j ≤ b
    · exact e i (by omega) j l le
    · rw [show j = b + 1 by omega]
      exact f i (by omega)

theorem two_of_sublinear (g : Growing X) (h : Sublinear X) : AsdimLE X 1 := by
  intro r hr
  let b := 4*r
  let K := ((tower 4)^2)^(b*b)
  let H := 2*(K*b)+10*b
  have hb : 1 ≤ b := by dsimp [b]; omega
  obtain ⟨I, hI⟩ := all_gaps h b (2*b) (by omega)
  obtain ⟨J, hJ⟩ := g (4*H+40*b+2)
  refine tail_two (max I J) (4*(2*H+10*b)) (X := X) ?_
  intro i hi
  let n := (X i).n
  let p := n-2*H
  have hn : 4*H+40*b+2 ≤ n := hJ i (by omega)
  have hp : p+2*H = n := by dsimp [p]; omega
  have gap (j : ℕ) (lo : 1 ≤ j) (up : j ≤ b) :
      Proper (X i).D j (tower (4 + (p-1-4*b)/j)) := by
    apply Proper.palette (hI i (by omega) _ lo up)
    apply tower_mono
    apply Nat.le_add_left_of_le
    apply (Nat.le_div_iff_mul_le lo).mpr
    have eq : n / (2*b) * (2*b) ≤ n := Nat.div_mul_le_self _ _
    have e := Nat.mul_le_mul_left (n/(2*b)) up
    rw [show n / (2*b) * (2*b) = 2*(n/(2*b)*b) by rw [Nat.mul_left_comm]] at eq
    change n / (2*b) * j ≤ p-1-4*b
    omega
  obtain ⟨c, vis, co⟩ := core_exists hb (show 4 ≤ 4 by omega) (by omega) gap
  exact two_colors (X i).serial hr hp (by omega) le_rfl rfl vis co

end ShiftGraphs
