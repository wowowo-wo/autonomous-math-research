import Entropic.Head

namespace Entropic.Regular
open Real Finset Classical
noncomputable section
variable {X : Type} [Fintype X] (G : Regular X) (E : Finset (X × X))
  (hne : E.Nonempty) (valid : ∀ p ∈ E, p.2 ∈ G.N p.1)

theorem head_size :
    (univ.filter fun x => head (G.directed E 0) x ≠ 0).card ≤ E.card := by
  apply le_trans _ (card_image_le (f := Prod.snd))
  apply card_le_card
  intro x hx
  by_contra hn
  apply (mem_filter.mp hx).2
  apply sum_eq_zero
  intro y _
  exact ite_eq_right (show (y,x) ∉ E from fun h => hn (mem_image.mpr ⟨_,h,rfl⟩))

include valid in
theorem head_max (x : X) : head (G.directed E 0) x ≤ G.d / (E.card:ℝ) := by
  rw [G.head_neigh (G.legal E valid 0)]
  calc
    _ ≤ ∑ _y ∈ G.N x, (1:ℝ)/E.card := by
      refine sum_le_sum fun y _ => ?_
      simp only [directed]
      split <;> first | exact le_rfl | positivity
    _ = _ := by rw [sum_const,nsmul_eq_mul,G.card,← mul_div_assoc,mul_one]

include hne valid in
theorem dominated (i : ℕ) (x y : X) :
    G.directed E (i+1) (x,y) ≤ 2 * G.edge (head (G.directed E 0)) i x y := by
  induction i generalizing x y with
  | zero =>
    let f := G.directed E 0
    have hf := G.directed_law E hne valid 0
    change G.move f (x,y) ≤ 2 * G.edge (head f) 0 x y
    rw [move,edge]
    by_cases h : y ∈ G.N x
    · simp only [ite_eq_left h]
      have sub : ∑ z ∈ (G.N x).erase y, f (z,x) ≤ head f x :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => hf.pos _)
      apply (div_le_iff₀ G.qp).mpr
      apply sub.trans
      rw [← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ G.dp]
      have hv : 0 ≤ head f x := (head_law hf).pos _
      linarith only [mul_le_mul_of_nonneg_left (show (G.d:ℝ) ≤ 2*G.q by
        unfold q; linarith [G.big]) hv]
    simp [h]
  | succ i ih =>
    change G.move (G.directed E (i+1)) (x,y) ≤ 2 * G.edge (head (G.directed E 0)) (i+1) x y
    rw [move,edge]
    by_cases h : y ∈ G.N x
    · simp only [ite_eq_left h,← mul_div_assoc,mul_sum]
      exact div_le_div_of_nonneg_right (sum_le_sum fun z _ => ih z x) G.qp.le
    simp [h]

include hne valid in
theorem head_dom (j : ℕ) (x : X) :
    head (G.directed E j) x ≤ 2 * G.K (head (G.directed E 0)) j x := by
  cases j with
  | zero =>
    rw [K]
    linarith [(head_law (G.directed_law E hne valid 0)).pos x]
  | succ i =>
    rw [G.head_neigh (G.legal E valid _),K,mul_sum]
    exact sum_le_sum fun y _ => G.dominated E hne valid i y x

include hne valid in
theorem edge_source (j s : ℕ) (js : j ≤ s)
    (window : (Fintype.card X : ℝ) ≤ E.card * G.q^(j+1)) (D : ℝ)
    (flat : ∀ α : X → ℝ, Law α → (∀ x, α x ≤ G.d / (E.card:ℝ)) →
      (univ.filter fun x => α x ≠ 0).card ≤ E.card →
      log (E.card:ℝ) + j*log G.q - D ≤ entropy (G.K α j)) :
    log ((G.d:ℝ)*Fintype.card X) - entropy (G.directed E s) ≤
      log (2*G.d) + 2*(D+log G.q+1) := by
  have ne : Nonempty X := ⟨hne.choose.1⟩
  have hn : 0 < (Fintype.card X:ℝ) := by exact_mod_cast Fintype.card_pos
  have he : 0 < (E.card:ℝ) := by exact_mod_cast card_pos.mpr hne
  have hw := log_le_log hn window
  rw [log_mul he.ne' (pow_pos G.qp _).ne',log_pow,Nat.cast_succ] at hw
  have h0 := head_law (G.directed_law E hne valid 0)
  have hj := G.directed_law E hne valid j
  have h := entropy_dom (head_law hj) (G.law _ h0 j) (G.head_dom E hne valid j) hn
  have hjs : entropy (G.directed E j) ≤ entropy (G.directed E s) :=
    G.directed_mono E hne valid js
  rw [log_mul G.dp.ne' hn.ne',log_mul (by norm_num : (2:ℝ) ≠ 0) G.dp.ne']
  linarith only [hw,h,hjs,entropy_head hj,flat _ h0 (G.head_max E valid) (G.head_size E)]

end
end Entropic.Regular
