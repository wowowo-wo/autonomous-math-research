import SumRank.Extraction
import SumRank.Line

/-! # Permutation and two-column tests on arbitrary rectangular arrays -/


namespace SumRank
noncomputable section
open Finset Equiv

variable {X Y : Type*} {d : X → Y → ℝ} {n : ℕ} {B : ℝ}

def Bound (d : X → Y → ℝ) (n : ℕ) (B : ℝ) : Prop :=
  ∀ (a : Fin n → X) (b : Fin n → Y), ¬ Gap (fun i j => d (a i) (b j)) B

def Swaps (d : X → Y → ℝ) (n : ℕ) (B : ℝ) : Prop :=
  ∀ (a : Fin n → X) (b : Fin n → Y),
    ∃ i j, i ≠ j ∧ loss (fun s t => d (a s) (b t)) i j ≤ B

theorem Swaps.bound (h : Swaps d n B) : Bound d n B := by
  intro a b g
  obtain ⟨i,j,ne,c⟩ := h a b
  exact (g.swap ne).not_ge c

theorem Swaps.larger (h : Swaps d n B) {m : ℕ} (le : n ≤ m) : Swaps d m B := by
  intro a b
  obtain ⟨i,j,e,u⟩ := h (a ∘ Fin.castLE le) (b ∘ Fin.castLE le)
  exact ⟨_,_,(Fin.castLE_injective le).ne e,u⟩

theorem Bound.test (h : Bound d n B)
    {m : ℕ} {C T : ℝ} (le : B ≤ T)
    (extract : ∀ (A : Fin m → Fin m → ℝ),
      (∀ i j, i ≠ j → C < loss A i j) → Minor A n T) :
    Swaps d m C := by
  intro a b
  by_contra! bad
  obtain ⟨c,e,g⟩ := extract (fun i j => d (a i) (b j)) bad
  exact h (a ∘ c) (b ∘ e) (fun p ne => le.trans_lt (g p ne))

theorem Bound.swaps (h : Bound d n B) (nn : 0 ≤ B) {T : ℝ} (t : B < T) :
    ∃ m, 2 ≤ m ∧ Swaps d m T := by
  have pos := nn.trans_lt t
  let η := (T-B)/(2*T)
  have den : 0 < 2*T := by linarith
  have ep : 0 < η := div_pos (by linarith) den
  have small : η < 1 := (div_lt_iff₀ den).mpr (by linarith)
  have le : B ≤ (1-η)*T := by
    have eq : η * (2*T) = T-B := div_mul_cancel₀ _ den.ne'
    linarith
  obtain ⟨N,s⟩ := extraction n ep small
  refine ⟨N+2,by omega,?_⟩
  intro a b
  by_contra! bad
  obtain ⟨c,e,g⟩ := s (N+2) (by omega) (fun i j => d (a i) (b j)) T pos.le bad
  exact h (a ∘ c) (b ∘ e) (fun p ne => le.trans_lt (g p ne))

theorem zero_test (n : ℕ) :
    ∃ N, ∀ m ≥ N, ∀ A : Fin m → Fin m → ℝ,
      (∀ i j, i ≠ j → 0 < loss A i j) → Minor A n 0 := by
  obtain ⟨N,e⟩ := extraction n (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
  exact ⟨N,fun m h A ls => by simpa only [mul_zero] using e m h A 0 le_rfl ls⟩

theorem loss_symm {I : Type*} (A : I → I → ℝ) (i j : I) :
    loss A i j = loss A j i := by
  unfold loss
  ring

end
end SumRank
