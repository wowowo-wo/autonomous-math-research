import SumRank.Pairs

/-! # Ramsey comparison and tropical rank of an ordinary sum -/


namespace SumRank
noncomputable section
open Finset Equiv

variable {X Y U V : Type*}

def HomogeneousPairs {n : ℕ} (c : Fin n → Fin n → Bool) {m : ℕ} (a : Fin m → Fin n) : Prop :=
  ∀ i j k l, i < j → k < l → c (a i) (a j) = c (a k) (a l)

theorem pairs (m : ℕ) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N, ∀ c : Fin n → Fin n → Bool,
    ∃ a : Fin m → Fin n, StrictMono a ∧ HomogeneousPairs c a := by
  obtain ⟨t,h⟩ := ramsey2 m Bool
  refine ⟨t+2,by omega,fun n hn c => ?_⟩
  have le : t ≤ n := by omega
  obtain ⟨a,s,p⟩ := h (fun i j => c (Fin.castLE le i) (Fin.castLE le j))
  exact ⟨Fin.castLE le ∘ a,fun _ _ g => s g,p⟩

theorem Swaps.increasing {n : ℕ} {d : X → Y → ℝ} {B : ℝ} (h : Swaps d n B)
    (a : Fin n → X) (b : Fin n → Y) :
    ∃ i j, i < j ∧ loss (fun s t => d (a s) (b t)) i j ≤ B := by
  obtain ⟨i,j,e,c⟩ := h a b
  rcases lt_or_gt_of_ne e with u|u
  · exact ⟨i,j,u,c⟩
  exact ⟨j,i,u,by rw [loss_symm]; exact c⟩

theorem combine {m n : ℕ} (h : ∀ c : Fin n → Fin n → Bool,
    ∃ a : Fin m → Fin n, StrictMono a ∧ HomogeneousPairs c a)
    {A D : Fin n → Fin n → ℝ} {B T : ℝ}
    (s : Swaps A m B) (u : Swaps D m T) :
    ∃ i j, i ≠ j ∧ loss (fun i j => A i j + D i j) i j ≤ B+T := by
  obtain ⟨a,inc,q⟩ := h (fun i j => decide (loss A i j ≤ B))
  obtain ⟨i,j,ij,lo⟩ := s.increasing a a
  obtain ⟨k,l,kl,low⟩ := u.increasing a a
  change loss A (a i) (a j) ≤ B at lo
  change loss D (a k) (a l) ≤ T at low
  have y := q k l i j kl ij
  simp [lo] at y
  refine ⟨a k,a l,(inc kl).ne,?_⟩
  unfold loss at *
  linarith

theorem Swaps.pull {d : X → Y → ℝ} {m : ℕ} {t : ℝ} (h : Swaps d m t)
    (a : U → X) (b : V → Y) : Swaps (fun i j => d (a i) (b j)) m t :=
  fun s u => h (a ∘ s) (b ∘ u)

theorem Swaps.product {d : X → X → ℝ} {e : Y → Y → ℝ} {m l : ℕ} {B T : ℝ}
    (h : Swaps d m B) (z : Swaps e l T) :
    ∃ n ≥ 2, Swaps (sumDist d e) n (B+T) := by
  obtain ⟨n,nn,good⟩ := pairs (m+l)
  refine ⟨n,nn,fun a b => ?_⟩
  exact combine (good n le_rfl)
    ((h.larger (Nat.le_add_right m l)).pull (fun i => (a i).1) (fun i => (b i).1))
    ((z.larger (Nat.le_add_left l m)).pull (fun i => (a i).2) (fun i => (b i).2))

theorem assignment_sum (r s : ℕ) {η : ℝ} (pos : 0 < η) (lt : η < 1) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N, ∀ {I : Type*} {J : Type*}
      (A D : I → J → ℝ) (B T : ℝ), 0 ≤ B → 0 ≤ T →
      Bound A r ((1-η)*B) → Bound D s ((1-η)*T) →
      Bound (fun i j => A i j + D i j) n (B+T) := by
  obtain ⟨k,f⟩ := extraction r pos lt
  obtain ⟨l,g⟩ := extraction s pos lt
  obtain ⟨N,nn,good⟩ := pairs (k+l)
  refine ⟨N,nn,fun n hn _ _ A D B T nb nt h u a b gap => ?_⟩
  have sa : Swaps A (k+l) B := h.test le_rfl (fun C => f _ (Nat.le_add_right k l) C B nb)
  have sd : Swaps D (k+l) T := u.test le_rfl (fun C => g _ (Nat.le_add_left l k) C T nt)
  obtain ⟨i,j,ne,c⟩ := combine (good n hn) (sa.pull a b) (sd.pull a b)
  exact (gap.swap ne).not_ge c

theorem rank_sum (r s : ℕ) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N, ∀ {I : Type*} {J : Type*} (A D : I → J → ℝ),
      Bound A (r+1) 0 → Bound D (s+1) 0 → Bound (fun i j => A i j + D i j) n 0 := by
  obtain ⟨N,nn,f⟩ := assignment_sum (r+1) (s+1) (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
  refine ⟨N,nn,fun n hn _ _ A D => ?_⟩
  simpa only [mul_zero,zero_add] using f n hn A D 0 0 le_rfl le_rfl

end
end SumRank
