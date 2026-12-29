import SumRank.Stairs

/-! # Subtracting row and column potentials -/


namespace SumRank
noncomputable section
open Finset Equiv

variable {n r : ℕ} {A : Fin n → Fin n → ℝ} {B e t : ℝ}

theorem Minor.pull {X Y : Type*} {M : X → X → ℝ} (a : Y → X)
    (h : Minor (fun i j => M (a i) (a j)) r t) : Minor M r t := by
  obtain ⟨s,u,hs⟩ := h
  exact ⟨a ∘ s,a ∘ u,hs⟩

def normalize (A : Fin n → Fin n → ℝ) (u v : Fin n) (i j : Fin n) :=
  A i j - A i v - (A u j - A u v)

theorem normalize_loss (u v i j : Fin n) : loss (normalize A u v) i j = loss A i j := by
  unfold loss normalize
  ring

theorem normalize_turn (u v i j k : Fin n) :
    turn (normalize A u v) i j k = turn A i j k := by
  unfold turn normalize
  ring

theorem normalize_minor {u v : Fin n} (h : Minor (normalize A u v) r t) : Minor A r t := by
  obtain ⟨s,y,h⟩ := h
  refine ⟨s,y,fun p hp => ?_⟩
  have z := h p hp
  simp only [normalize,sum_sub_distrib] at z
  have eq := Equiv.sum_comp p (fun i => A u (y i))
  linarith only [eq,z]

def rect (A : Fin n → Fin n → ℝ) (i j k l : Fin n) := A i k + A j l - A i l - A j k

def UniformTurns (A : Fin n → Fin n → ℝ) : Prop :=
  (∀ i j k, i < j → j < k → 0 ≤ turn A i j k) ∨
  ((∀ i j k, i < j → j < k → turn A i j k < 0) ∧
   (∀ i j k, k < j → j < i → turn A i j k < 0))

theorem UniformTurns.restrict {m : ℕ} (z : UniformTurns A) {a : Fin m → Fin n} (s : StrictMono a) :
    UniformTurns (fun i j => A (a i) (a j)) := by
  rcases z with h|⟨h,g⟩
  · exact .inl fun _ _ _ u v => h _ _ _ (s u) (s v)
  exact .inr ⟨fun _ _ _ u v => h _ _ _ (s u) (s v),fun _ _ _ u v => g _ _ _ (s u) (s v)⟩

theorem flat_case (big : 2*r+4 ≤ n)
    (ls : ∀ i j, i ≠ j → B < loss A i j)
    (flat : ∀ i j k l, i < j → j < k → k < l → -e ≤ rect A i j k l ∧ rect A i j k l ≤ e)
    (z : UniformTurns A)
    (nn : 0 ≤ t) (en : 0 ≤ e) (cost : t ≤ B - (2+2*r)*e) : Minor A r t := by
  let u : Fin n := ⟨0,by omega⟩
  let v : Fin n := ⟨n-1,by omega⟩
  let a : Fin (n-2) → Fin n := fun i => ⟨i.val+1,by omega⟩
  have sa : StrictMono a := by intro i j lt; simp only [a,Fin.lt_def]; omega
  let C := normalize A u v
  have fl : Flat (fun i j => C (a i) (a j)) e := by
    intro i j lt
    have g : a j < v := by simp only [a,v,Fin.lt_def]; omega
    have f : u < a i := by simp only [u,a,Fin.lt_def]; omega
    have w := flat u _ _ v f (sa lt) g
    unfold rect at w
    dsimp only [C,normalize]
    constructor <;> linarith
  have l (i j : Fin (n-2)) (lt : i < j) :
      B < loss (fun i j => C (a i) (a j)) i j := by
    change B < loss (normalize A u v) (a i) (a j)
    rw [normalize_loss]
    exact ls _ _ (sa lt).ne
  have zz : UniformTurns C := by simpa only [C,UniformTurns,normalize_turn] using z
  have budget : t ≤ B - 2*e := by
    have aux : 0 ≤ (r : ℝ) * e := mul_nonneg (Nat.cast_nonneg r) en
    linarith
  apply normalize_minor (u := u) (v := v)
  apply Minor.pull a
  rcases zz.restrict sa with s|⟨s,g⟩
  · exact interlace (by omega) l fl s (by linarith) cost
  exact principal (by omega) l fl s g nn budget

end
end SumRank
