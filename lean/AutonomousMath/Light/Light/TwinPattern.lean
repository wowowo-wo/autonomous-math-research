import Light.MeshCompletion
import Light.RadialTheorem

namespace Light.Twin
open Set
noncomputable section

/-- Half the number of longitudinal steps, the number of leaf gaps,
and the transverse coordinate in units of one step. -/
structure Pattern where
  n : ℕ
  w : ℕ
  pos : 0 < n
  small : w < n
  z : ℕ → ℕ → ℝ
  start : ∀ i, z i 0 = 0
  stop : ∀ i ≤ w, z i n = 2 * (i : ℝ) - w
  step : ∀ i ≤ w, ∀ k < n, dist (z i k) (z i (k+1)) ≤ 1

def line (n : ℕ) (hn : 0 < n) : Pattern where
  n := n
  w := 0
  pos := hn
  small := hn
  z := fun _ _ => 0
  start _ := rfl
  stop := by intro i hi; simp [Nat.eq_zero_of_le_zero hi]
  step := by intros; simp

/-- The stem is followed by two opposite runs of length n. Each run
then continues with a copy of the previous tree minus its stem. -/
def fork (n : ℕ) (s : ℝ) (z : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k ≤ n then s * ((k-1 : ℕ) : ℝ) else s*n + z (k-n)

theorem fork_step {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : |s| = 1)
    {z : ℕ → ℝ} (hz : z 1 = 0) (step : ∀ k < n, dist (z k) (z (k+1)) ≤ 1)
    (k : ℕ) (hk : k < 2*n) : dist (fork n s z k) (fork n s z (k+1)) ≤ 1 := by
  by_cases h : k < n
  · rw [fork,fork,ite_eq_left h.le,ite_eq_left (show k+1 ≤ n from h),Real.dist_eq,← mul_sub,abs_mul,hs,one_mul]
    cases k with
    | zero => norm_num
    | succ k => simp [Nat.cast_add]
  by_cases e : k = n
  · subst k
    rw [fork,fork,ite_eq_left le_rfl,ite_eq_right (by omega),Nat.add_sub_cancel_left,hz,add_zero,
      Real.dist_eq,← mul_sub,abs_mul,hs,one_mul,Nat.cast_sub hn]
    norm_num
  rw [fork,fork,ite_eq_right (by omega),ite_eq_right (by omega),dist_add_left,
    show k+1-n = k-n+1 by omega]
  exact step _ (by omega)

def double (p : Pattern) (h : p.w+1 = p.n) (stem : ∀ i ≤ p.w, p.z i 1 = 0) : Pattern where
  n := 2*p.n
  w := 2*p.n-1
  pos := by have := p.pos; omega
  small := by have := p.pos; omega
  z := fun i => if i < p.n then fork p.n (-1) (p.z i) else fork p.n 1 (p.z (i-p.n))
  start := by intro i; split <;> simp [fork]
  stop := by
    intro i hi
    have hh := p.pos
    have eq : ((2*p.n-1 : ℕ) : ℝ) = 2*(p.n:ℝ)-1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; rfl
    split
    · rw [fork, ite_eq_right (by omega), show 2*p.n-p.n = p.n by omega, p.stop _ (by omega),eq]
      have he : (p.w:ℝ) + 1 = p.n := by exact_mod_cast h
      linarith
    · rw [fork, ite_eq_right (by omega), show 2*p.n-p.n = p.n by omega, p.stop _ (by omega),eq,
        Nat.cast_sub (by omega)]
      have he : (p.w:ℝ) + 1 = p.n := by exact_mod_cast h
      linarith
  step := by
    intro i hi k hk
    split
    · exact fork_step p.pos (by norm_num) (stem _ (by omega)) (p.step _ (by omega)) k hk
    · exact fork_step p.pos (by norm_num) (stem _ (by omega)) (p.step _ (by omega)) k hk

def tree : (m : ℕ) → {p : Pattern // p.n = 2^m ∧ p.w+1 = p.n ∧ ∀ i ≤ p.w, p.z i 1 = 0}
  | 0 => ⟨line 1 (by decide), rfl, rfl, by intros; rfl⟩
  | m+1 => by
    obtain ⟨p,hn,hw,hz⟩ := tree m
    refine ⟨double p hw hz,?_,?_,?_⟩
    · change 2*p.n = _
      rw [hn,pow_succ,mul_comm]
    · change 2*p.n-1+1 = 2*p.n
      have := p.pos
      omega
    · intro i _
      have h : 1 ≤ p.n := p.pos
      simp only [double]
      split <;> simp [fork,h]

end
end Light.Twin
