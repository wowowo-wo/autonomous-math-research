import LevelTrees.Round
import LevelTrees.Gadget
import LevelTrees.RatioBase

/-! # Iteration from one matched edge -/

namespace LevelTrees
open Finset
open scoped Classical
noncomputable section
namespace Board

def seedNet (H : ℝ) (h : 0 < H) : Net Bool Unit where
  l _ := false
  r _ := true
  w _ := H
  c _ := id
  extra _ _ _ := False
  pos _ := h
  basis i j := by simp
  span f hf := by
    have := hf ()
    rintro (_|_) (_|_) <;> simp [this]
  strict h := h.elim
  extra_pos h := h.elim

def seed (H : ℝ) (h : 0 < H) : Board Bool Unit where
  N := seedNet H h
  m := Bool.not
  rev := Bool.not_not
  ne x := by cases x <;> decide
  eq x := by
    let N := seedNet H h
    have q := (N.cheap_edge ()).trans (N.full_edge ()).symm
    cases x
    · exact q
    · exact (N.cheap_symm _ _).trans (q.trans (N.full_symm _ _))
  act := univ
  marks := univ
  rest := []
  mate _ _ := rfl
  inc := le_rfl
  used i _ := ⟨false,by simp [seedNet]⟩
  valid := by simp
  cover g hg := by
    have q : g false = g true := hg.1 () (mem_univ _)
    rintro (_|_) <;> simp [q]

def count (h a : ℕ) := 2 + 2*(h^2+h-1) * ∑ i ∈ range a, (h^2)^i

variable {h : ℕ}
theorem iteration (hh : 4 ≤ h) (a : ℕ) (ha : a ≤ h) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (P : Board V E),
      P.seen 0 ∧ (∀ x, base h ^ (h-a) ≤ P.label x) ∧
      (∀ i ∈ P.act, P.N.w i = base h ^ (h-a)) ∧
      Fintype.card V = count h a ∧
      P.act.card = (h^2)^a ∧
      (a+1:ℝ)*((h:ℝ)^2)^h ≤ P.lower ∧
      P.upper ≤ base h ^ h + a * (h:ℝ) * base h ^ (h-1) := by
  have hg := base_gt_one hh
  have hp := zero_lt_one.trans hg
  have hs : (h:ℝ)^2 ≤ base h := by
    have t : (4:ℝ) ≤ h := by exact_mod_cast hh
    unfold base
    linarith

  induction a with
  | zero =>
    let P := seed (base h ^ h) (pow_pos hp _)
    have label (x) : P.label x = base h ^ h := by
      have q : P.N.full false true = base h ^ h := P.N.full_edge ()
      cases x
      · exact q
      · exact (P.N.full_symm _ _).trans q
    refine ⟨Bool,Unit,inferInstance,inferInstance,P,?_,fun x => (label x).ge,
      fun _ _ => rfl,by simp [count],by simp [P,seed],?_,?_⟩
    · intro t _
      by_cases ht : t ≤ base h ^ h
      · convert P.N.same using 1
        ext x
        simp [Upper.level,label,ht]
      · convert Same.empty P.N.cheap P.N.full using 1
        ext x
        simp [Upper.level,label,ht]
    · simpa [P,seed,seedNet,lower] using pow_le_pow_left₀ (sq_nonneg _) hs h
    · simp [upper,P,seed,bill,seedNet]
  | succ a ih =>
    obtain ⟨V,E,hV,hE,P,seen,mn,act,n,na,lo,up⟩ := ih (by omega)
    let D := base h ^ (h-(a+1))
    have hd : 1 ≤ D := one_le_pow₀ hg.le
    have dd : base h ^ (h-a) = base h * D := by
      rw [show h-a = h-(a+1)+1 by omega,pow_succ']
    have lt : D < base h * D := lt_mul_of_one_lt_left (zero_lt_one.trans_le hd) hg
    obtain ⟨U,J,hU,hJ,nu,⟨A⟩⟩ := device h hh D hd
    have ac (i) (hi : i ∈ P.act) : P.N.w i = base h * D := (act i hi).trans dd
    have cnt : (P.hits (base h * D)).card = (h^2)^a := by
      rw [hits,filter_true_of_mem ac,na]
    have hv : P.seen D := fun t ht => seen t (by linarith)

    obtain ⟨W,F,hW,hF,Q,qseen,mq,aq,nq,nqa,qlo,qup⟩ :=
      P.finish_step A lt _ cnt (fun i hi => Or.inl (ac i hi)) hv
        (fun x => lt.le.trans (dd.ge.trans (mn x)))
    refine ⟨W,F,hW,hF,Q,qseen,mq,aq,?_,?_,?_,?_⟩
    · rw [nq,n,nu,count,count,sum_range_succ]
      ring
    · rw [na] at nqa
      rw [pow_succ]
      omega
    · rw [qlo, Nat.cast_succ, Nat.cast_pow, Nat.cast_pow]
      have bound : ((h:ℝ)^2)^h ≤ ((h:ℝ)^2)^a * (h:ℝ)^2 * D := by
        have hd' : ((h:ℝ)^2)^(h-(a+1)) ≤ D := pow_le_pow_left₀ (by positivity) hs _
        rw [← pow_succ]
        apply le_trans _ (mul_le_mul_of_nonneg_left hd' (by positivity : 0 ≤ ((h:ℝ)^2)^(a+1)))
        rw [← pow_add, Nat.add_sub_of_le ha]
      linarith only [bound,lo]
    · have bound : ((h:ℝ)^2)^a * D ≤ base h ^ (h-1) := by
        apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) hs a)
          (zero_le_one.trans hd))
        unfold D
        rw [← pow_add, show a+(h-(a+1)) = h-1 by omega]
      refine qup.trans ?_
      rw [Nat.cast_succ,Nat.cast_pow,Nat.cast_pow]
      linarith only [up, mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg h)]

end Board

end
end LevelTrees
