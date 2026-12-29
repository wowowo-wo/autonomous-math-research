import LevelTrees.Iterate
import LevelTrees.Fill
import LevelTrees.Prices
import LevelTrees.Ratio

/-! # Matched instances of every sufficiently large even order -/

namespace LevelTrees
open Finset
open scoped Classical
noncomputable section

namespace Board

theorem count_large (h : ℕ) (hh : 4 ≤ h) : h ≤ count h h := by
  have b : 1 ≤ h^2 := by nlinarith
  have s : h ≤ ∑ i ∈ range h, (h^2)^i := by
    have t := sum_le_sum (s := range h) (fun i _ => one_le_pow₀ b (n := i))
    simpa using t
  have c : 1 ≤ 2 * (h^2+h-1) := by omega
  unfold count
  exact s.trans ((Nat.le_mul_of_pos_left _ c).trans (Nat.le_add_left _ _))

theorem pick_height {n : ℕ} (hn : count 4 4 ≤ n) :
    ∃ h, 4 ≤ h ∧ count h h ≤ n ∧ n < count (h+1) (h+1) := by
  have h : ∃ a, n < count (a+4) (a+4) :=
    ⟨n,lt_of_lt_of_le (by omega : n < n+4) (count_large _ (by omega))⟩
  have t := Nat.find_spec h
  generalize ha : Nat.find h = a at t
  cases a with
  | zero => exact (not_lt_of_ge hn t).elim
  | succ a =>
    have s := Nat.find_min h (show a < Nat.find h by omega)
    exact ⟨a+4,by omega,le_of_not_gt s,t⟩

theorem expanded (h : ℕ) (hh : 4 ≤ h) (a : ℕ) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (P : Board V E),
      P.seen 0 ∧ Fintype.card V = count h h + 2*a ∧
      ((h:ℝ)+1)*((h:ℝ)^2)^h ≤ P.lower ∧ P.upper ≤ 2 * base h ^ h := by
  obtain ⟨V,E,hV,hE,P,obs,mn,act,n,na,lo,up⟩ := iteration hh h le_rfl
  rw [Nat.sub_self,pow_zero] at mn act
  have ne : P.act.Nonempty :=
    card_pos.mp (na.symm ▸ (show 0 < (h^2)^h from pow_pos (pow_pos (by omega) _) _))
  obtain ⟨e,he⟩ := ne
  obtain ⟨W,F,hW,hF,Q,seen,nq,ql,qu⟩ := P.pad a 1 one_pos obs mn ⟨e,he,act e he⟩
  refine ⟨W,F,hW,hF,Q,seen,by rw [nq,n],lo.trans ql,qu.trans ?_⟩
  have h4 : 4 ≤ (h : ℝ) := by exact_mod_cast hh
  have hb : (h:ℝ) * h + 1 ≤ base h := by unfold base; nlinarith
  have one := one_le_pow₀ (base_gt_one hh).le (n := h-1)
  have eq : base h * base h ^ (h-1) = base h ^ h := by
    rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  linarith only [up,one,eq,mul_le_mul_of_nonneg_right hb (zero_le_one.trans one)]

theorem boards {n : ℕ} (large : count 4 4 ≤ n) (ev : Even n) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (P : Board V E),
      P.seen 0 ∧ Fintype.card V = n ∧ Nonempty V ∧
      (rounds n:ℝ) * P.upper ≤ 60 * P.lower := by
  obtain ⟨h,hh,le,lt⟩ := pick_height large
  have even : Even (count h h) := by unfold count; rw [mul_assoc]; exact ⟨1+ (h^2+h-1)*(∑ i ∈ range h, (h^2)^i),by omega⟩
  obtain ⟨a,ha⟩ : ∃ a, n = count h h + 2 * a := by
    obtain ⟨x,hx⟩ := ev
    obtain ⟨y,hy⟩ := even
    exact ⟨x-y,by omega⟩
  obtain ⟨V,E,hV,hE,P,obs,hc,lo,up⟩ := expanded h hh a
  have size := hc.trans ha.symm
  have ne : Nonempty V := Fintype.card_pos_iff.mp (by
    rw [size]
    exact lt_of_lt_of_le (by omega : 0 < h) ((count_large h hh).trans le))
  exact ⟨V,E,hV,hE,P,obs,size,ne,rounds_compare hh
    (lt.le.trans (card_upper (by omega : 4 ≤ h+1) le_rfl)) up lo⟩

end Board

end
end LevelTrees
