import R013Packed
import R013Bits
import R013Neighbors
namespace P14
open Windows
lemma fl {α : Type} (f : α → Bool) (x : α) (xs : List α) :
    ((x::xs).filter f).length = (if f x then 1 else 0) + (xs.filter f).length := by
  cases h : f x <;> simp [h,Nat.add_comm]

def score (z i : Nat) := if (!z.testBit (i+6) && around z i == 4) then 1 else 0
lemma triple_eq (z : Nat) : triple z = score z 0 + score z 1 + score z 2 := by
  simp only [triple,fl,List.filter_nil,List.length_nil,Nat.add_zero,score,Nat.add_assoc]
lemma get_count (k : Nat) (hk : k < 32768) : get counts k = triple k := by
  simp [Windows.get,counts,hk]
lemma cell (M : Finset Pt) (q : Pt) (z i : Nat)
    (h0 : z.testBit (i+0) = decide ((q.1+(-1),q.2+(-1)) ∈ M))
    (h1 : z.testBit (i+1) = decide ((q.1+(0),q.2+(-1)) ∈ M))
    (h2 : z.testBit (i+2) = decide ((q.1+(1),q.2+(-1)) ∈ M))
    (h5 : z.testBit (i+5) = decide ((q.1+(-1),q.2+(0)) ∈ M))
    (h6 : z.testBit (i+6) = decide ((q.1+(0),q.2+(0)) ∈ M))
    (h7 : z.testBit (i+7) = decide ((q.1+(1),q.2+(0)) ∈ M))
    (h10 : z.testBit (i+10) = decide ((q.1+(-1),q.2+(1)) ∈ M))
    (h11 : z.testBit (i+11) = decide ((q.1+(0),q.2+(1)) ∈ M))
    (h12 : z.testBit (i+12) = decide ((q.1+(1),q.2+(1)) ∈ M)) :
    score z i = if four M q then 1 else 0 := by
  have ha : (around z i : ℤ) = cnt M q := by
    rw [cnt_sum]
    rw [Nat.add_zero] at h0
    simp only [around,fl,List.filter_nil,List.length_nil,Nat.add_zero,h0,h1,h2,h5,h7,h10,h11,h12,decide_eq_true_eq,Nat.add_assoc]
  have center : z.testBit (i+6) = decide (q ∈ M) := by simpa using h6
  have he : around z i = 4 ↔ cnt M q = 4 := by omega
  simp [score,center,he,four]

lemma board_lt (M : Finset Pt) (p : Pt) : board M p < 33554432 := pack_lt _ 25
def cut (z r : Nat) := (z >>> (5*r)) &&& 32767
lemma cut_bit (M : Finset Pt) (p : Pt) (r i : Nat) (hi : i < 15) (hr : r < 3) :
    (cut (board M p) r).testBit i =
      decide ((p.1 + (↑((5*r+i)%5) : ℤ) - 2, p.2 + (↑((5*r+i)/5) : ℤ) - 2) ∈ M) := by
  have hb : (32767:Nat).testBit i = true := by
    have test : ∀ j : Fin 15, (32767:Nat).testBit j.val = true := by decide
    exact test ⟨i,hi⟩
  simp [cut,Nat.testBit_and,hb,Nat.testBit_shiftRight,board,pack_bit,show 5*r+i < 25 by omega]
lemma cut_lt (z r : Nat) : cut z r < 32768 :=
  Nat.lt_succ_of_le Nat.and_le_right

def total (z : Nat) := triple (cut z 0) + triple (cut z 1) + triple (cut z 2)
set_option maxHeartbeats 3000000 in
theorem g_total (M A : Finset Pt) (p : Pt) (h : ∀ q ∈ A, four M q) :
    cnt A p ≤ (total (board M p) : ℤ) := by
  have e0 : score (cut (board M p) 0) 0 =
      if four M (p.1+(-1),p.2+(-1)) then 1 else 0 := by
    apply cell <;> rw [cut_bit _ _ _ _ (by decide) (by decide)] <;>
      apply decide_eq_decide.mpr <;> apply Iff.of_eq <;> congr 2 <;> omega
  have e1 : score (cut (board M p) 0) 1 =
      if four M (p.1+(0),p.2+(-1)) then 1 else 0 := by
    apply cell <;> rw [cut_bit _ _ _ _ (by decide) (by decide)] <;>
      apply decide_eq_decide.mpr <;> apply Iff.of_eq <;> congr 2 <;> omega
  have e2 : score (cut (board M p) 0) 2 =
      if four M (p.1+(1),p.2+(-1)) then 1 else 0 := by
    apply cell <;> rw [cut_bit _ _ _ _ (by decide) (by decide)] <;>
      apply decide_eq_decide.mpr <;> apply Iff.of_eq <;> congr 2 <;> omega
  have e5 : score (cut (board M p) 1) 0 =
      if four M (p.1+(-1),p.2+(0)) then 1 else 0 := by
    apply cell <;> rw [cut_bit _ _ _ _ (by decide) (by decide)] <;>
      apply decide_eq_decide.mpr <;> apply Iff.of_eq <;> congr 2 <;> omega
  have e7 : score (cut (board M p) 1) 2 =
      if four M (p.1+(1),p.2+(0)) then 1 else 0 := by
    apply cell <;> rw [cut_bit _ _ _ _ (by decide) (by decide)] <;>
      apply decide_eq_decide.mpr <;> apply Iff.of_eq <;> congr 2 <;> omega
  have e10 : score (cut (board M p) 2) 0 =
      if four M (p.1+(-1),p.2+(1)) then 1 else 0 := by
    apply cell <;> rw [cut_bit _ _ _ _ (by decide) (by decide)] <;>
      apply decide_eq_decide.mpr <;> apply Iff.of_eq <;> congr 2 <;> omega
  have e11 : score (cut (board M p) 2) 1 =
      if four M (p.1+(0),p.2+(1)) then 1 else 0 := by
    apply cell <;> rw [cut_bit _ _ _ _ (by decide) (by decide)] <;>
      apply decide_eq_decide.mpr <;> apply Iff.of_eq <;> congr 2 <;> omega
  have e12 : score (cut (board M p) 2) 2 =
      if four M (p.1+(1),p.2+(1)) then 1 else 0 := by
    apply cell <;> rw [cut_bit _ _ _ _ (by decide) (by decide)] <;>
      apply decide_eq_decide.mpr <;> apply Iff.of_eq <;> congr 2 <;> omega
  have := g_le M A p h
  unfold total
  rw [triple_eq,triple_eq,triple_eq,e0,e1,e2,e5,e7,e10,e11,e12]
  omega

theorem center (M : Finset Pt) (p : Pt) :
    (board M p).testBit 12 = decide (p ∈ M) := by
  simp [board,pack_bit]
theorem first_empty (M : Finset Pt) (p : Pt)
    (first : ∀ q ∈ M, p.2 ≤ q.2 ∧ (q.2 = p.2 → p.1 ≤ q.1)) :
    board M p &&& 4095 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < 12
  · have h : (p.1 + (↑(i%5) : ℤ) - 2, p.2 + (↑(i/5) : ℤ) - 2) ∉ M := by
      intro he
      have := first _ he
      dsimp at this
      omega
    simp only [board,pack_bit,decide_eq_false h,Bool.and_false,Bool.false_and,Nat.zero_testBit]
  · have hb : (4095:Nat).testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 4095 < 2^12)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hb]
theorem counts_eq (z : Nat) (hz : z < 33554432) :
    Windows.get counts (z &&& 32767) + Windows.get counts ((z >>> 5) &&& 32767) +
    Windows.get counts (z >>> 10) = total z := by
  have ht : z >>> 10 < 32768 := by rw [Nat.shiftRight_eq_div_pow]; omega
  have h : z >>> 10 &&& 32767 = z >>> 10 := by
    rw [show 32767 = (2:Nat)^15 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt ht
  have lo (x : Nat) : x &&& 32767 < 32768 := Nat.lt_succ_of_le Nat.and_le_right
  rw [get_count _ (lo z),get_count _ (lo (z >>> 5)),get_count _ ht]
  unfold total cut
  change _ = triple (z &&& 32767) + triple ((z >>> 5) &&& 32767) + triple (z >>> 10 &&& 32767)
  rw [h]
end P14
