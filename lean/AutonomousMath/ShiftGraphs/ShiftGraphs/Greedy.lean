import ShiftGraphs.Repeated

/-! # Two colors from greedy marks away from periodic words -/

namespace ShiftGraphs
namespace Greedy

open Marks
variable {K b H r : ℕ} {f g : ℕ → Fin K}

/-- A position is marked unless a strictly smaller label has already claimed
a position within distance `b`. Positions carrying equal labels do not block
each other. -/
def Marked (b : ℕ) (f : ℕ → Fin K) (i : ℕ) : Prop :=
  ∀ j : ℕ, j ≤ i+b → i ≤ j+b → (f j).val < (f i).val → ¬Marked b f j
termination_by (f i).val

theorem nearby (i : ℕ) : ∃ j : ℕ, Marked b f j ∧ j ≤ i+b ∧ i ≤ j+b := by
  by_cases h : Marked b f i
  · exact ⟨i, h, by omega, by omega⟩
  rw [Marked] at h
  push Not at h
  obtain ⟨j, jl, ju, _, m⟩ := h
  exact ⟨j, m, jl, ju⟩

theorem tied {i j : ℕ} (mi : Marked b f i) (mj : Marked b f j)
    (u : j ≤ i+b) (v : i ≤ j+b) : f i = f j := by
  apply Fin.ext
  by_contra e
  rcases lt_or_gt_of_ne e with h | h
  · rw [Marked] at mj
    exact mj i v u h mi
  · rw [Marked] at mi
    exact mi j u v h mj

/-- Deciding whether to mark a label of value at most `a` only needs labels
at distance at most `a*b`. Each recursive step strictly decreases the label. -/
theorem transfer {d : ℤ} {i j : ℕ} (a : ℕ)
    (h : Match H r f g d) (h' : Match H r g f (-d))
    (e : (i:ℤ) = j+d) (m : Marked b g j) (le : (g j).val ≤ a)
    (il : r + a*b ≤ i) (iu : i + a*b + r ≤ 2*H)
    (jl : r + a*b ≤ j) (ju : j + a*b + r ≤ 2*H) : Marked b f i := by
  induction a generalizing d i j f g with
  | zero =>
    have eq := h i j (by omega) (by omega) e
    rw [Marked]
    intro k _ _ hk
    rw [eq] at hk
    omega
  | succ a ih =>
    rw [Nat.succ_mul] at il iu jl ju
    have eq := h i j (by omega) (by omega) e
    rw [Marked] at m ⊢
    intro k ku kl hk mk
    let s := ((k:ℤ)-d).toNat
    have es : (k:ℤ) = s+d := by
      dsimp [s]
      omega
    have eq' := h k s (by omega) (by omega) es
    have hs : (g s).val < (g j).val := by rwa [← eq, ← eq']
    apply m s (by omega) (by omega) hs
    exact ih (i := s) h' (by rwa [neg_neg]) (by omega) mk
      (by omega) (by omega) (by omega) (by omega) (by omega)

theorem translated {d : ℤ} {i : ℕ} (lo : -(r:ℤ) ≤ d) (hi : d ≤ r)
    (h : Match H r f g d) (h' : Match H r g f (-d)) (m : Marked b g i)
    (il : 2*r+K*b ≤ i) (iu : i+K*b+2*r ≤ 2*H) :
    ∃ j : ℕ, (j:ℤ) = i+d ∧ Marked b f j := by
  let j := ((i:ℤ)+d).toNat
  have e : (j:ℤ) = i+d := by
    dsimp [j]
    omega
  exact ⟨j, e, transfer K h h' e m (Nat.le_of_lt (g i).isLt)
    (by omega) (by omega) (by omega) (by omega)⟩

def Latest (b U : ℕ) (f : ℕ → Fin K) (i : ℕ) : Prop :=
  Marked b f i ∧ i ≤ U ∧ ∀ j, Marked b f j → j ≤ U → j ≤ i

theorem latest (U : ℕ) (hu : b ≤ U) :
    ∃ i : ℕ, Latest b U f i ∧ U ≤ i+2*b := by
  classical
  obtain ⟨j, mj, up, low⟩ := nearby (b := b) (f := f) (U-b)
  let s := (Finset.range (U+1)).filter (Marked b f)
  have js : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), mj⟩
  have ne : s.Nonempty := ⟨j, js⟩
  have mem := Finset.mem_filter.mp (s.max'_mem ne)
  have below := Finset.mem_range.mp mem.1
  have large := Finset.le_max' s j js
  refine ⟨s.max' ne, ⟨mem.2, by omega, ?_⟩, by omega⟩
  intro k mk ku
  exact Finset.le_max' s k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), mk⟩)

/-- A blue pair has both translated marks below the cutoff. For a red pair,
the translated marks lie close enough that they coincide or carry equal labels. -/
theorem consistent {i j : ℕ} {d : ℤ} (lo : -(r:ℤ) ≤ d) (hi : d ≤ r)
    (h : Match H r f g d) (h' : Match H r g f (-d))
    (hb : b = 4*r) (hh : 2*(K*b)+100*b ≤ H)
    (lf : Latest b (H+r) f i) (lg : Latest b (H+r) g j)
    (li : H+r ≤ i+2*b) (lj : H+r ≤ j+2*b)
    (same : i+r < H ↔ j+r < H)
    (unique : ∀ u v : ℕ, u ≤ 2*H → v ≤ 2*H → u < v → v ≤ u+b → f u ≠ f v) :
    (i:ℤ) = j+d := by
  have iu := lf.2.1
  have ju := lg.2.1
  obtain ⟨v, ve, mv⟩ := translated lo hi h h' lg.1 (by omega) (by omega)
  by_cases blue : i+r < H
  · obtain ⟨u, ue, mu⟩ := translated (by omega) (by omega) h'
      (by rwa [neg_neg]) lf.1 (by omega) (by omega)
    have := lf.2.2 v mv (by omega)
    have := lg.2.2 u mu (by omega)
    omega
  · have eq := tied lf.1 mv (by omega) (by omega)
    rcases lt_trichotomy i v with l | e | l
    · exact (unique i v (by omega) (by omega) l (by omega) eq).elim
    · omega
    · exact (unique v i (by omega) (by omega) l (by omega) eq.symm).elim

end Greedy

/-- Away from periodic middles, the two-color rule selects offsets in a
common interval of width `2*b`. Consecutive windows of the same color
select the same absolute position. -/
theorem greedy {A : Type} {D : A → A → Prop} {r b H K p n : ℕ}
    {c : Word A → Fin K} (_hr : 1 ≤ r) (hb : b = 4*r)
    (hh : 2*(K*b)+100*b ≤ H) (hn : p+2*H = n) (_hp : 20*b < p)
    (hc : Visible p c) (co : Core D p b c) :
    ∃ col : Word A → Fin 2, ∃ t : Word A → ℕ, (∀ x, t x ≤ 2*b) ∧
      ∀ x y l d, Path D n x y l d → l ≤ r → col x = col y →
        ¬Periodic n (2*H+6*b) b x → ¬Periodic n (2*H+6*b) b y →
          (t x : ℤ) = t y + d := by
  choose s hs using fun x : Word A =>
    Greedy.latest (b := b) (f := labels c x) (H+r) (by omega)
  let col : Word A → Fin 2 := fun x => if s x+r < H then 1 else 0
  refine ⟨col, fun x => s x - (H+r-2*b), ?_, ?_⟩
  · intro x
    have := (hs x).1.2.1
    dsimp only
    omega
  · intro x y l d walk hl eq nx _
    have same : s x+r < H ↔ s y+r < H := by
      simp only [col] at eq
      split at eq <;> split at eq <;> omega
    have disp := walk.disp
    have li := (hs x).2
    have lj := (hs y).2
    have e := Greedy.consistent (by omega) (by omega)
      (path_labels hn hl walk hc) (path_labels hn hl walk.rev hc) hb hh
      (hs x).1 (hs y).1 li lj same
      (fun _ _ u v le near equal => nx (repeated hn co walk.valid.1 u v le near equal))
    dsimp only
    omega

end ShiftGraphs
