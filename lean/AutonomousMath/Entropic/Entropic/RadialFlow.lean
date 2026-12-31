import Entropic.Kernel

namespace Entropic.Radial
open Real Finset
noncomputable section
variable {X : Type} [Fintype X] (q : ℝ) (K : ℕ → X → ℝ)

def D : ℕ → X → ℝ
  | 0 => fun x => 2*K 0 x
  | i+1 => fun x => (2*(q+1)*K (i+1) x + D i x)/q

def V : ℕ → X → ℝ
  | 0 => fun _ => 0
  | i+1 => V i + D q K i

variable (hq : 2 ≤ q) (law : ∀ i, Law (K i))

include hq law in
theorem dpos (i : ℕ) (x : X) : 0 ≤ D q K i x := by
  induction i with
  | zero => simpa [D] using mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ((law 0).pos x)
  | succ i ih =>
    rw [D]
    exact div_nonneg (add_nonneg (mul_nonneg (by linarith) ((law _).pos x)) ih) (by linarith)

theorem mass_add (f g : X → ℝ) : mass (f+g) = mass f + mass g := by
  simp [mass,sum_add_distrib]

include hq law in
theorem mass_step (i : ℕ) :
    q*mass (D q K (i+1)) = 2*(q+1) + mass (D q K i) := by
  have tot : ∑ x, K (i+1) x = 1 := (law _).total
  unfold mass
  rw [mul_sum]
  have eq (x : X) : q * D q K (i+1) x = 2*(q+1)*K (i+1) x + D q K i x := by
    rw [D,mul_div_cancel₀ _ (by linarith : q ≠ 0)]
  simp_rw [eq]
  rw [sum_add_distrib,← mul_sum,tot,mul_one]

include law in
theorem mass_zero : mass (D q K 0) = 2 := by
  have tot : ∑ x, K 0 x = 1 := (law 0).total
  simp [mass,D,← mul_sum,tot]

include hq law in
theorem mass_bound (i : ℕ) : mass (D q K i) ≤ 6 := by
  induction i with
  | zero => rw [mass_zero q K law]; norm_num
  | succ i ih =>
    apply le_of_mul_le_mul_left _ (show 0 < q by linarith)
    rw [mass_step q K hq law]
    linarith

include hq law in
theorem mass_error (j : ℕ) :
    |mass (V q K j + K j) - j*(2*(q+1)/(q-1))| ≤ 20 := by
  have eq : (q-1)*mass (V q K j) = j*(2*(q+1)) + q*(2-mass (D q K j)) := by
    induction j with
    | zero => rw [mass_zero q K law]; simp [V,mass]
    | succ i ih =>
      rw [V,mass_add,Nat.cast_succ]
      linarith [mass_step q K hq law i]
  have hn : 0 ≤ mass (D q K j) := sum_nonneg fun x _ => dpos q K hq law j x
  have hp : 0 < q-1 := by linarith
  have lo := mul_le_mul_of_nonneg_left (mass_bound q K hq law j) (by linarith : 0 ≤ q)
  have hi := mul_nonneg (show 0 ≤ q by linarith) hn
  rw [mass_add,(law j).total,← mul_div_assoc,abs_le]
  constructor
  · rw [le_sub_comm,div_le_iff₀ hp]
    linarith
  rw [sub_le_comm,le_div_iff₀ hp]
  linarith

variable (Q : Kernel X) (first : Q.act (K 0) = K 1)
  (step : ∀ i x, (q+1)*Q.act (K (i+1)) x = K i x + q*K (i+2) x)

include hq first step in
theorem balance (i : ℕ) (x : X) :
    D q K i x - Q.act (D q K i) x = 2*(K i x - K (i+1) x) := by
  induction i with
  | zero =>
    have he : Q.act (D q K 0) x = 2*Q.act (K 0) x := by
      unfold Kernel.act
      rw [mul_sum]
      exact sum_congr rfl fun y _ => by rw [D]; ring
    rw [he,first,D]
    ring
  | succ i ih =>
    have hq' : q ≠ 0 := by linarith
    have he : q * Q.act (D q K (i+1)) x =
        2*(q+1)*Q.act (K (i+1)) x + Q.act (D q K i) x := by
      unfold Kernel.act
      rw [mul_sum,mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun y _ => ?_
      rw [D,mul_left_comm q,mul_div_cancel₀ _ hq']
      ring
    apply mul_left_cancel₀ hq'
    rw [mul_sub,he,D,mul_div_cancel₀ _ hq']
    linarith only [ih,step i x]

include hq law first step in
theorem flow (j : ℕ) : Flow Q (K 0) (K j) (V q K j) := by
  induction j with
  | zero =>
    exact ⟨law 0,law 0,fun x => le_rfl,fun x => by simp [V,Kernel.act]⟩
  | succ i ih =>
    rw [V]
    refine ⟨law 0,law _,fun x => add_nonneg (ih.pos x) (dpos q K hq law i x),?_⟩
    intro x
    have he : Q.act (V q K i + D q K i) x = Q.act (V q K i) x + Q.act (D q K i) x := by
      simp [Kernel.act,mul_add,sum_add_distrib]
    rw [he,Pi.add_apply]
    linarith only [ih.balance x,balance q K hq Q first step i x]

end
end Entropic.Radial
