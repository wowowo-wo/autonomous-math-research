import HellyGap.ManyOrder
import HellyGap.SubGap
import HellyGap.Cycle

/-! Simultaneous dependence on the order bound and the error budget. -/
namespace HellyGap

variable {a n k l : ℕ}

theorem Subdivision.size {V : Type} [Finite V] (G : SimpleGraph V) (hl : 0 < l) :
    Nat.card (Space G l) ≤ Nat.card V * Nat.card V * l := by
  refine (order G l).trans ?_
  have h : Nat.card V ≤ Nat.card V * Nat.card V := Nat.le_mul_self _
  rw [show Nat.card V * Nat.card V * l =
    Nat.card V * Nat.card V * (l-1+1) from congrArg _ (by omega : l = l-1+1), Nat.mul_succ]
  omega

theorem Many.size_square (hk : 4 ≤ k) (hn : 2 ≤ n)
    (b : 2*k+1 ≤ Nat.log 2 (Nat.log 2 n)) :
    Nat.card (Vertex k) * Nat.card (Vertex k) ≤ n := by
  have up := (order_le k).trans (budget_order hk)
  refine (Nat.mul_le_mul up up).trans ?_
  have hl : 0 < Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (show 2^1 ≤ n from hn)
  have h := (Nat.pow_le_pow_right (show 0 < 2 by decide) b).trans
    (Nat.pow_log_le_self 2 hl.ne')
  rw [← pow_add, ← mul_two, ← pow_succ]
  exact (Nat.pow_le_pow_right (by decide) h).trans (Nat.pow_log_le_self 2 (by omega))

theorem Many.large_order (ha : 0 < a) (hn : 2 ≤ n/a)
    (b : 9 ≤ Nat.log 2 (Nat.log 2 (n/a))) :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V), G.Connected ∧ Nat.card V ≤ n ∧
      equalGap G ≤ a ∧ tripleGap G ≤ a ∧
      a * (1 + Nat.log 2 (Nat.log 2 (n/a))) ≤ 170 * hellyGap G := by
  let h := (Nat.log 2 (Nat.log 2 (n/a)) - 1)/8
  let k := 4*h
  have hp : 1 ≤ h := by omega
  have hk : 4 ≤ k := by omega
  have bound : 1 + Nat.log 2 (Nat.log 2 (n/a)) ≤ 17*h := by omega
  have m := Nat.mul_le_mul_left a bound
  rw [mul_left_comm] at m
  obtain ⟨c,e,t,_⟩ := square_tests (show 2 ≤ k by omega)
  have g : h ≤ hellyGap (square k) :=
    (show h ≤ k/4 by omega).trans (square_gap (by omega) (show Even k from ⟨2*h,by omega⟩))
  by_cases low : a < 3
  · have sz := square_order hn hk (by omega)
    have := Nat.mul_le_mul_right h (show a ≤ 2 by omega)
    exact ⟨Vertex k,inferInstance,square k,c,sz.trans (Nat.div_le_self _ _),
      (equalGap_le e).trans ha,(tripleGap_le t).trans ha,by omega⟩
  let l := a/3
  have hl : 0 < l := by omega
  have sz := size_square hk hn (by omega)
  have vol := Nat.mul_le_mul sz (show l ≤ a by omega)
  refine ⟨Subdivision.Space (square k) l,inferInstance,Subdivision.graph (square k) l,
    Subdivision.connected c hl,(Subdivision.size _ hl).trans (vol.trans (Nat.div_mul_le_self _ _)),
    (equalGap_le (Subdivision.equal c hl e)).trans (by omega),
    (tripleGap_le (Subdivision.triples c hl t)).trans (by omega),?_⟩
  have lowgap := (Nat.mul_le_mul_left l g).trans (Subdivision.estimates c hl).1
  have := Nat.mul_le_mul_right h (show a ≤ 5*l by omega)
  rw [Nat.mul_assoc] at this
  have left : l ≤ l*h := Nat.le_mul_of_pos_right _ hp
  omega

/-- Together with `helly_gap_size_cutoff` this gives the dependence on both
parameters, down to four vertices and allowing errors larger than the order. -/
theorem order_examples (ha : 0 < a) (hn : 4 ≤ n) :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V), G.Connected ∧ Nat.card V ≤ n ∧
      equalGap G ≤ a ∧ tripleGap G ≤ a ∧
      min n (a * (1 + Nat.log 2 (Nat.log 2 (n/a)))) ≤ 170 * hellyGap G := by
  by_cases h : 9 ≤ Nat.log 2 (Nat.log 2 (n/a))
  · have enough : 2 ≤ n/a := by
      by_contra! h'
      have e := (show ∀ j : ℕ, j < 2 → j = 0 ∨ j = 1 by intros; omega) _ h'
      rcases e with e|e <;> simp [e] at h
    obtain ⟨V,f,G,c,sz,e,t,z⟩ := Many.large_order ha enough h
    exact ⟨V,f,G,c,sz,e,t,(min_le_right _ _).trans z⟩
  let l := min a (n/4)
  have hl : 0 < l := by omega
  obtain ⟨e,g,t⟩ := Cycle.gaps hl
  refine ⟨Cycle.Vertex l,inferInstance,Cycle.graph l,Cycle.connected hl,?_,by omega,by omega,?_⟩
  · rw [Cycle.order]; omega
  · have := Nat.mul_le_mul_left a
      (by omega : 1 + Nat.log 2 (Nat.log 2 (n/a)) ≤ 9)
    omega

/-- The upper bound on the same integer scale as `order_examples`. -/
theorem order_upper {V : Type} [Finite V] {G : SimpleGraph V} (hg : G.Connected)
    (ha : 0 < a) (hn : Nat.card V ≤ n) (he : equalGap G ≤ a) (ht : tripleGap G ≤ a) :
    hellyGap G ≤ 26 * min n (a * (1 + Nat.log 2 (Nat.log 2 (n/a)))) := by
  have h := helly_gap_size_cutoff hg ha ht he
  have u := Nat.lt_pow_succ_log_self (show 1 < 2 by decide) (n/a)
  have v := Nat.lt_pow_succ_log_self (show 1 < 2 by decide) (Nat.log 2 (n/a))
  have m : Nat.clog 2 (Nat.clog 2 (Nat.card V / a)) ≤ Nat.log 2 (Nat.log 2 (n/a))+1 :=
    Nat.clog_le_of_le_pow ((Nat.clog_le_of_le_pow
      ((Nat.div_le_div_right hn).trans u.le)).trans (Nat.succ_le_of_lt v))
  rw [min_def n]
  split
  · omega
  refine (h.trans (min_le_right _ _)).trans ?_
  rw [mul_comm a, ← mul_assoc]
  exact Nat.mul_le_mul_right a (by omega)

end HellyGap
