import RootedBallCounts.SharpUpper
import RootedBallCounts.LowerUniform

namespace RootedBallCounts
namespace Graphs
open SimpleGraph Real
open scoped Classical

/-- Eventual linear lower bound on the observed radius. -/
def LinearRadius (R : ℕ → ℕ) : Prop := ∃ M N : ℕ, ∀ n ≥ N, n ≤ M * R n

/-- A polynomial bound on the number of graph types with one deck. -/
def PolynomialOutput (R : ℕ → ℕ) (P : ∀ n, SimpleGraph (Fin n) → Prop) : Prop :=
  ∃ d N : ℕ, ∀ n ≥ N, ∀ (K : ℕ) (E : Fin K → SimpleGraph (Fin n)),
    (∀ i, P n (E i)) → (∀ i j, Nonempty (E i ≃g E j) → i = j) →
    (∃ i, ∀ j, SameDeck (R n) (E i) (E j)) → K ≤ n^d

def SubcubicTree (n : ℕ) (G : SimpleGraph (Fin n)) :=
  G.IsTree ∧ ∀ x, G.degree x ≤ 3

private theorem sq_lower {k : ℕ} (h : 4 ≤ k) : k*k ≤ 2^k := by
  induction k, h using Nat.le_induction with
  | base => decide
  | succ k h ih =>
    rw [pow_succ]
    nlinarith

theorem many_outputs (R : ℕ → ℕ) (pos : ∀ n, 1 ≤ n → 1 ≤ R n)
    (poly : PolynomialOutput R SubcubicTree) : LinearRadius R := by
  obtain ⟨d,N,h⟩ := poly
  refine ⟨max 32 (288*d),max N (2^(64*d+20)),?_⟩
  intro n hn
  have big := (max_le_iff.mp hn).2
  have a : 2^20 ≤ n := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 20 ≤ 64*d+20 by omega)).trans big
  by_cases small : 32 * R n ≤ n
  · obtain ⟨K,T,count,trees,degree,deck,dist⟩ :=
      Caterpillar.uniform_tree_lower a (pos n (by omega)) small
    have b := h n ((max_le_iff.mp hn).1) K T (fun i => ⟨trees i,degree i⟩)
      (fun i j e => e.elim (dist i j)) deck
    have e := count.trans (Nat.pow_le_pow_left b _)
    rw [← pow_mul] at e
    have l := (Nat.pow_le_pow_iff_right (by omega : 1 < n)).mp e
    have loglarge := (Nat.le_log_iff_pow_le (by decide : 1 < 2)
      (by omega : n ≠ 0)).mpr big
    have sq := (sq_lower (show 4 ≤ Nat.log 2 n by omega)).trans (Nat.pow_log_le_self 2
      (by omega : n ≠ 0))
    have loss : 32*d*(Nat.log 2 n+3) ≤ n := by
      have p := Nat.mul_le_mul (show 64*d ≤ Nat.log 2 n by omega)
        (show Nat.log 2 n + 3 ≤ 2 * Nat.log 2 n by omega)
      nlinarith only [p,sq]
    apply le_trans _ (Nat.mul_le_mul_right _ (le_max_right _ _))
    nlinarith only [loss,l]
  · exact le_trans (le_of_not_ge small) (Nat.mul_le_mul_right _ (le_max_left _ _))

private theorem lin_estimate {n R M : ℝ} (hn : 2 ≤ n) (hr : 1 ≤ R) (hrn : R ≤ n)
    (hM : n ≤ M * R) (grow : 2*M ≤ R) :
    log (2*n/R) ≤ R ∧
    n/R * (log n + log (2*n/R)^2) ≤ M * (1 + (2*M)^2/log 2) * log n := by
  have rp : 0 < R := by linarith
  have np : 0 < n := by linarith
  have bound := (div_le_iff₀ rp).mpr hM
  have lower : 1 ≤ n/R := (one_le_div rp).mpr hrn
  have mp : 0 ≤ M := by linarith
  have log2 := log_pos (by norm_num : (1:ℝ) < 2)
  have logn := log_le_log (by norm_num : (0:ℝ) < 2) hn
  rw [mul_div_assoc 2]
  have lo : 0 ≤ log (2*(n/R)) := log_nonneg (by linarith)
  have hi : log (2*(n/R)) ≤ 2*M :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  refine ⟨hi.trans grow,?_⟩
  have ys := pow_le_pow_left₀ lo hi 2
  have factor := mul_le_mul_of_nonneg_right (one_le_div log2 |>.mpr logn)
    (sq_nonneg (2*M))
  have e : log n + log (2*(n/R))^2 ≤ (1+(2*M)^2/log 2) * log n := by
    rw [add_mul,one_mul,div_mul_eq_mul_div, mul_comm ((2*M)^2), ← div_mul_eq_mul_div]
    linarith
  rw [mul_assoc M]
  exact mul_le_mul bound e (add_nonneg (log2.le.trans logn) (sq_nonneg _)) mp

theorem polynomial_outputs (R : ℕ → ℕ) (pos : ∀ n, 1 ≤ n → 1 ≤ R n)
    (order : ∀ n, R n ≤ n) (linear : LinearRadius R) :
    PolynomialOutput R (fun _ G => G.Connected) := by
  obtain ⟨M,N,h⟩ := linear
  let L := C * (1 + C * exp C)
  let b := L * ((M:ℝ) * (1 + (2*M)^2/log 2))
  refine ⟨⌈b⌉₊,max N (2*M*M+2),?_⟩
  intro n hn K E conn diff deck
  obtain ⟨i,de⟩ := deck
  have a := h n (max_le_iff.mp hn).1
  have g := (max_le_iff.mp hn).2
  have big : 2 ≤ n := by omega
  have hr := pos n (by omega)
  have growing : 2*M ≤ R n := by
    by_contra! lt
    have := Nat.mul_le_mul_left M lt.le
    nlinarith only [a,g,this]
  obtain ⟨y,z⟩ := lin_estimate (n := n) (R := R n) (M := M)
    (by exact_mod_cast big) (by exact_mod_cast hr) (by exact_mod_cast order n)
    (by exact_mod_cast a) (by exact_mod_cast growing)
  have bound := large_radius E conn diff
    (fun x => (E i).induce (closed (E i) x (R n))) (fun x => center (E i) x (R n))
    le_rfl (fun j => allowed_of_deck (de j)) (by simpa) hr
    (by simpa using order n) (by simpa using y)
  simp only [Fintype.card_fin,cost] at bound
  have lp : 0 ≤ L := mul_nonneg C_nonnegative (add_nonneg zero_le_one
    (mul_nonneg C_nonnegative (exp_nonneg _)))
  have upper := bound.trans (mul_le_mul_of_nonneg_left z lp)
  rw [← mul_assoc L] at upper
  have kn : 1 ≤ K := Nat.succ_le_of_lt (Nat.zero_le i.val |>.trans_lt i.isLt)
  rw [max_eq_right (by exact_mod_cast kn : (1:ℝ) ≤ K)] at upper
  have np : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have kp : (0:ℝ) < K := Nat.cast_pos.mpr kn
  have last := upper.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil b) (log_nonneg np))
  rw [← log_pow] at last
  have e := (log_le_log_iff kp (pow_pos (zero_lt_one.trans_le np) _)).mp last
  exact_mod_cast e

/-- A degree-free criterion. It suffices to test trees of maximum degree three. -/
theorem output_threshold (R : ℕ → ℕ) (pos : ∀ n, 1 ≤ n → 1 ≤ R n)
    (order : ∀ n, R n ≤ n) :
    (PolynomialOutput R (fun _ G => G.Connected) ↔ LinearRadius R) ∧
    (PolynomialOutput R SubcubicTree ↔ LinearRadius R) := by
  have smaller : PolynomialOutput R (fun _ G => G.Connected) →
      PolynomialOutput R SubcubicTree := by
    rintro ⟨d,N,h⟩
    exact ⟨d,N,fun n hn K E t => h n hn K E (fun i => (t i).1.connected)⟩
  have f := polynomial_outputs R pos order
  have g := many_outputs R pos
  exact ⟨⟨g ∘ smaller,f⟩,⟨g,smaller ∘ f⟩⟩

end Graphs
end RootedBallCounts
