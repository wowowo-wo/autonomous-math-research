import PlanarHull.Realization
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.EquivFin

/-! # Encoding a full sup norm box by nondecreasing profiles -/


namespace PlanarHull
noncomputable section


variable {I : Type*} [Fintype I] [Nonempty I] {n : ℕ}

namespace Profile

def rank (i : I) := (Fintype.equivFin I i).val

def atRank (n : ℕ) (i : I) := n * rank i

def site (n : ℕ) (h : Fintype.card I ≤ n) (i : I) : Index (2*n*(2*n)) :=
  ⟨2 * atRank n i + n,by
    have hn := Fintype.card_pos (α := I)
    have hi : rank i < Fintype.card I := (Fintype.equivFin I i).isLt
    unfold atRank
    nlinarith [Nat.mul_le_mul_left n (show rank i + 1 ≤ n by omega)]⟩

def rise (n : ℕ) (z : I → ℝ) (t : Index (2*n*(2*n))) (i : I) :=
  min ((atRank n i : ℝ) + z i) ((t.val : ℝ) - atRank n i)

def encode (n : ℕ) (z : I → ℝ) (t : Index (2*n*(2*n))) :=
  max 0 (Finset.univ.sup' Finset.univ_nonempty (rise n z t))

variable {z v : I → ℝ} {t s : Index (2*n*(2*n))}

theorem under (i : I) : rise n z t i ≤ encode n z t :=
  (Finset.le_sup' (rise n z t) (Finset.mem_univ i)).trans (le_max_right _ _)

theorem above {b : ℝ} (hb : 0 ≤ b) (h : ∀ i, rise n z t i ≤ b) :
    encode n z t ≤ b := max_le hb (Finset.sup'_le _ _ (fun i _ => h i))

theorem slope (n : ℕ) (z : I → ℝ) : Ramp (encode n z) := by
  refine ⟨fun _ => le_max_left _ _,?_,?_,?_⟩
  · intro t
    apply above (by positivity)
    intro i
    have ht : (t.val:ℝ) ≤ ↑(2*n*(2*n) : ℕ) := by exact_mod_cast Nat.le_of_lt_succ t.isLt
    exact (min_le_right _ _).trans ((sub_le_self _ (Nat.cast_nonneg _)).trans ht)
  · intro t s ts
    have le : (t.val:ℝ) ≤ s.val := by exact_mod_cast (show t.val ≤ s.val from ts)
    apply above (le_max_left _ _)
    intro i
    exact (min_le_min le_rfl (sub_le_sub_right le _)).trans (under i)
  intro t s ts
  have le : (t.val:ℝ) ≤ s.val := by exact_mod_cast (show t.val ≤ s.val from ts)
  rw [sub_le_iff_le_add]
  apply above (add_nonneg (sub_nonneg.mpr le) (le_max_left _ _))
  intro i
  have h : rise n z t i ≤ encode n z t := under i
  unfold encode at h
  unfold rise at h ⊢
  rcases le_total ((atRank n i:ℝ)+z i) ((t.val:ℝ)-atRank n i) with l|l
  · rw [min_eq_left l] at h
    exact (min_le_left _ _).trans (by linarith)
  rw [min_eq_right l] at h
  exact (min_le_right _ _).trans (by linarith)

theorem bound {d : ℝ} (dn : 0 ≤ d) (diff : ∀ i, z i ≤ v i + d) :
    encode n z t ≤ encode n v t + d := by
  apply above (add_nonneg (le_max_left _ _) dn)
  intro i
  have h : rise n v t i ≤ encode n v t := under i
  unfold encode at h
  unfold rise at h ⊢
  rcases le_total ((atRank n i:ℝ)+v i) ((t.val:ℝ)-atRank n i) with l|l
  · rw [min_eq_left l] at h
    exact (min_le_left _ _).trans (by linarith [diff i])
  rw [min_eq_right l] at h
  exact (min_le_right _ _).trans (by linarith)

theorem sample (h : Fintype.card I ≤ n) (g : ∀ i, 0 ≤ z i ∧ z i ≤ n) (i : I) :
    encode n z (site n h i) = (atRank n i : ℝ) + z i := by
  have e : ((site n h i).val:ℝ) = 2*(atRank n i:ℝ)+n := by
    simp only [site,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  apply le_antisymm
  · apply above (add_nonneg (Nat.cast_nonneg _) (g i).1)
    intro j
    unfold rise
    rw [e]
    rcases lt_trichotomy (rank j) (rank i) with lt|eq|gt
    · have d : (atRank n j : ℝ) + n ≤ atRank n i := by
        exact_mod_cast (show n*rank j + n ≤ n*rank i from by
          simpa only [Nat.mul_succ] using Nat.mul_le_mul_left n (Nat.succ_le_of_lt lt))
      exact (min_le_left _ _).trans (by linarith [(g j).2,(g i).1])
    · have eq' : j = i := (Fintype.equivFin I).injective (Fin.ext eq)
      subst j
      exact min_le_left _ _
    have d : (atRank n i : ℝ) + n ≤ atRank n j := by
      exact_mod_cast (show n*rank i + n ≤ n*rank j from by
        simpa only [Nat.mul_succ] using Nat.mul_le_mul_left n (Nat.succ_le_of_lt gt))
    exact (min_le_right _ _).trans (by linarith [(g i).1])
  apply le_trans _ (under i)
  unfold rise
  rw [e]
  exact le_min le_rfl (by linarith [(g i).2])

end Profile

end
end PlanarHull
