import DeckOne.Extremum
import DeckOne.Box

/-! The leading logarithm of maximum ambiguity at radius one, uniformly
over all maximum degree bounds from three through the order. -/

namespace DeckOne
open SimpleGraph
open scoped Classical
noncomputable section

variable {n d K j : ℕ} {a : Bool}

theorem upper_sparse (hn : 6 ≤ n) (hd : 3 ≤ d) (h : K ∈ sizes n d a) :
    K ≤ reference n d * 2^(300*n*d) := by
  obtain ⟨V,J,f,hj,G,C,hv,_,conn,deg,inj,_,_⟩ := h
  obtain ⟨r⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have bound := sparse_count G conn d deg inj r
  rw [hv,Fintype.card_fin] at bound
  have cmp := choices_sparse (m := n/2) (r := n%2) (by omega) (by omega)
    hd (k := rank n d) rfl
  rw [show 2*(n/2)+n%2 = n by omega] at cmp
  apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos n)
  apply (bound.trans (Nat.mul_le_mul_right _ cmp)).trans
  have est := Nat.mul_le_mul_right n.factorial
    (Nat.mul_le_mul_left (reference n d) (sparse_loss (n := n) hd))
  apply le_trans _ est
  exact le_of_eq (by unfold reference base; ac_rfl)

theorem family_upper (hn : 6 ≤ n) (hd : 3 ≤ d) (h : K ∈ sizes n d a) :
    K ≤ reference n d * loss n d := by
  unfold loss
  rcases le_total (2^(300*n*d)) (n^(300*n*(n.sqrt+1))) with b|b
  · rw [min_eq_left b]
    exact upper_sparse hn hd h
  · rw [min_eq_right b]
    exact upper_dense hn hd h

theorem extremal (hn : 6 ≤ n) (hd : 3 ≤ d) (le : d ≤ n) (a : Bool) :
    maximum n d a ∈ sizes n d a ∧
    reference n d ≤ maximum n d a * loss n d ∧
    maximum n d a ≤ reference n d * loss n d := by
  obtain ⟨K,hK,b⟩ := witness hn hd a
  have lim : BddAbove (sizes n d a) :=
    ⟨reference n d * loss n d,fun _ h => family_upper hn hd h⟩
  have mem : maximum n d a ∈ sizes n d a := Nat.sSup_mem ⟨K,hK⟩ lim
  exact ⟨mem,b.trans (Nat.mul_le_mul (le_csSup lim hK) (overhead_le_loss (by omega) hd le)),family_upper hn hd mem⟩

/-- For every prescribed logarithmic relative precision there is a threshold
independent of the degree bound. Both the maximum for one exact deck and the
maximum for one list have leading log equal to that of the same binomial
power. This statement contains no asymptotic estimate as an assumption. -/
theorem uniform (j : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ d, 3 ≤ d → d ≤ n → ∀ a : Bool,
      reference n d ^ j ≤ maximum n d a ^ (j+1) ∧
      maximum n d a ^ j ≤ reference n d ^ (j+1) := by
  refine ⟨max (cutoff j) (cutoff (j+1)),?_⟩
  intro n hn d hd le a
  obtain ⟨x,y⟩ := max_le_iff.mp hn
  have h : 6 ≤ n := by
    have := (max_le_iff.mp x).1
    omega
  obtain ⟨_,p,q⟩ := extremal h hd le a
  have hk : rank n d ≤ n/2/2 := min_le_right _ _
  exact ⟨squeeze_lower (base_positive hk) p
    (loss_power y rfl hd le (show rank n d = _ by rfl)),
    squeeze_upper q (loss_power x rfl hd le (show rank n d = _ by rfl))⟩

end
end DeckOne
