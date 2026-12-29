import ShiftGraphs.Fixed
import Mathlib.Data.Finset.Max

/-! # Selecting weak local minima, including ties -/
namespace ShiftGraphs
namespace Marks

variable {K b r : ℕ} {f g : ℕ → Fin K}

def Mark (b : ℕ) (f : ℕ → Fin K) (i : ℕ) : Prop :=
  ∀ j, j ≤ i+b → i ≤ j+b → f i ≤ f j

theorem descend (i a : ℕ) (h : (f i).val ≤ a) :
    ∃ t, Mark b f t ∧ t ≤ i+a*b ∧ i ≤ t+a*b := by
  by_cases m : Mark b f i
  · exact ⟨i, m, by omega, by omega⟩
  unfold Mark at m
  push Not at m
  obtain ⟨j,u,v,hj⟩ := m
  have hj' : (f j).val < (f i).val := hj
  cases a with
  | zero => omega
  | succ a =>
    obtain ⟨t, ht, s, s'⟩ := descend j a (by omega)
    rw [Nat.succ_mul]
    exact ⟨t, ht, by omega, by omega⟩
termination_by a

def Last (b U : ℕ) (f : ℕ → Fin K) (i : ℕ) : Prop :=
  Mark b f i ∧ i ≤ U ∧ ∀ j, Mark b f j → j ≤ U → j ≤ i

theorem last_exists (H : ℕ) (h : 2*(K*b) ≤ H) :
    ∃ i, Last b (H+r) f i ∧ H ≤ i+2*(K*b) := by
  classical
  let a := H-K*b
  obtain ⟨i, hi, u, v⟩ := descend (b := b) (f := f) a K (Nat.le_of_lt (f a).isLt)
  have iu : i ≤ H := by dsimp [a] at u; omega
  have il : H ≤ i + 2*(K*b) := by dsimp [a] at v; omega
  let s := (Finset.range (H+r+1)).filter (Mark b f)
  have si : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi⟩
  have ne : s.Nonempty := ⟨_, si⟩
  refine ⟨s.max' ne, ⟨(Finset.mem_filter.mp (s.max'_mem ne)).2,
    Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp (s.max'_mem ne)).1),
    fun j hj ju => Finset.le_max' _ j
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hj⟩)⟩, ?_⟩
  have := Finset.le_max' s i si
  omega

/-- The labels are read on a common part of the two lists. -/
def Match (H r : ℕ) (f g : ℕ → Fin K) (d : ℤ) : Prop :=
  ∀ i j : ℕ, r ≤ i → i+r ≤ 2*H → (i:ℤ) = j + d → f i = g j

theorem copy {H i : ℕ} {d : ℤ} (lo : -(r:ℤ) ≤ d) (hi : d ≤ r) (h : Match H r f g d)
    (m : Mark b g i) (il : 2*r + b ≤ i) (iu : i + b+2*r ≤ 2*H) :
    ∃ j : ℕ, (j:ℤ) = i+d ∧ f j = g i ∧ Mark b f j := by
  let j := ((i:ℤ)+d).toNat
  have e : (j:ℤ) = i+d := by dsimp [j]; omega
  have eq := h j i (by omega) (by omega) e
  refine ⟨j, e, eq, ?_⟩
  intro k kl ku
  let s := ((k:ℤ)-d).toNat
  have ee : (k:ℤ) = s+d := by dsimp [s]; omega
  rw [eq, h k s (by omega) (by omega) ee]
  exact m _ (by omega) (by omega)


theorem selected {H i j : ℕ} {d : ℤ}
    (lo : -(r:ℤ) ≤ d) (hi : d ≤ r) (h : Match H r f g d) (h' : Match H r g f (-d))
    (hr : 1 ≤ r) (hh : 2*(K*b)+10*b ≤ H) (hb : 4*r = b)
    (lf : Last b (H+r) f i) (lg : Last b (H+r) g j)
    (li : H ≤ i+2*(K*b)) (lj : H ≤ j+2*(K*b))
    (e : i+r < H ↔ j+r < H) :
    f i = g j ∧ -(b:ℤ) ≤ j+d-i ∧ (j:ℤ)+d-i ≤ b := by
  have iu := lf.2.1
  have ju := lg.2.1
  obtain ⟨v, ve, he, mv⟩ := copy lo hi h lg.1 (by omega) (by omega)
  obtain ⟨u, ue, he', mu⟩ := copy (by omega) (by omega) h' lf.1 (by omega) (by omega)
  by_cases hblue : i+r < H
  · have := lf.2.2 v mv (by omega)
    have := lg.2.2 u mu (by omega)
    exact ⟨h i j (by omega) (by omega) (by omega), by omega, by omega⟩
  · have m₁ := lf.1 v (by omega) (by omega)
    have m₂ := lg.1 u (by omega) (by omega)
    rw [he] at m₁
    rw [he'] at m₂
    exact ⟨le_antisymm m₁ m₂, by omega, by omega⟩

end Marks
end ShiftGraphs
