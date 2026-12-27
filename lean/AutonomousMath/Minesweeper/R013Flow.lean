import R013P14
import R013Packed
import R013Bits

namespace P14
open Windows Finset

def west (M : Finset Pt) (p : Pt) : ℤ :=
  (get horiz (compressed (board M p)) : ℤ) - 8

def north (M : Finset Pt) (p : Pt) : ℤ :=
  (get vert (board M p &&& 1048575) : ℤ) - 8

/-- Each shifted and masked group depends only on columns zero through three. -/
private theorem group_eq (x y d mask : ℕ)
    (h : ∀ j, j < 25 → j%5 < 4 → x.testBit j = y.testBit j)
    (hm : mask < 2^20)
    (hh : ∀ i : Fin 20, mask.testBit i = true → d+i.val < 25 ∧ (d+i.val)%5 < 4) :
    ((x >>> d) &&& mask) = ((y >>> d) &&& mask) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_shiftRight]
  cases he : mask.testBit i with
  | false => simp
  | true =>
    have hi : i < 20 := by
      have hbit := Nat.testBit_mod_two_pow mask 20 i
      rw [Nat.mod_eq_of_lt hm,he] at hbit
      by_contra hn
      simp [hn] at hbit
    obtain ⟨hl,hr⟩ := hh ⟨i,hi⟩ he
    rw [h (d+i) hl hr]

theorem compressed_eq (x y : ℕ)
    (h : ∀ j, j < 25 → j%5 < 4 → x.testBit j = y.testBit j) :
    compressed x = compressed y := by
  have g₀ := group_eq x y 0 15 h (by decide) (by decide)
  rw [Nat.shiftRight_zero,Nat.shiftRight_zero] at g₀
  unfold compressed
  rw [g₀, group_eq x y 1 240 h (by decide) (by decide),
    group_eq x y 2 3840 h (by decide) (by decide),
    group_eq x y 3 61440 h (by decide) (by decide),
    group_eq x y 4 983040 h (by decide) (by decide)]

private theorem east_board (M : Finset Pt) (p : Pt) :
    compressed (board M (shift (1,0) p)) = compressed (board M p >>> 1) := by
  apply compressed_eq
  intro j hj hj'
  have h₁ : 1+j < 25 := by omega
  have hx : ((1+j)%5:ℕ) = 1+j%5 := by omega
  have hy : ((1+j)/5:ℕ) = j/5 := by omega
  simp only [Nat.testBit_shiftRight,board,pack_bit,shift,hx,hy,decide_eq_true hj,
    decide_eq_true h₁,Bool.true_and,Int.natCast_add,Int.natCast_one,add_assoc,add_zero]

theorem east_eq (M : Finset Pt) (p : Pt) :
    west M (shift (1,0) p) = (get horiz (compressed (board M p >>> 1)) : ℤ) - 8 := by
  unfold west
  rw [east_board]

private theorem south_board (M : Finset Pt) (p : Pt) :
    board M (shift (0,1) p) &&& 1048575 = board M p >>> 5 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,show (1048575:ℕ) = 2^20 - 1 by decide,
    Nat.testBit_two_pow_sub_one,Nat.testBit_shiftRight]
  by_cases hi : i < 20
  · have h₁ : 5+i < 25 := by omega
    have h₂ : i < 25 := by omega
    have hx : ((5+i)%5:ℕ) = i%5 := by omega
    have hy : ((5+i)/5:ℕ) = 1+i/5 := by omega
    simp only [board,pack_bit,shift,hx,hy,decide_eq_true hi,decide_eq_true h₁,
      decide_eq_true h₂,Bool.true_and,Bool.and_true,Int.natCast_add,Int.natCast_one,
      add_assoc,add_zero]
  · have h₁ : ¬ 5+i < 25 := by omega
    simp [board,pack_bit,hi,h₁]

theorem south_eq (M : Finset Pt) (p : Pt) :
    north M (shift (0,1) p) = (get vert (board M p >>> 5) : ℤ) - 8 := by
  unfold north
  rw [south_board]

private theorem empty_flows : get horiz (compressed 0) = 8 ∧ get vert (0 &&& 1048575) = 8 := by
  native_decide

theorem support (M : Finset Pt) :
    ∃ U : Finset Pt, ∀ p ∉ U, west M p = 0 ∧ north M p = 0 := by
  let U := (M ×ˢ range 25).image fun (z : Pt × ℕ) =>
    (z.1.1 - Int.ofNat (z.2%5) + 2, z.1.2 - Int.ofNat (z.2/5) + 2)
  refine ⟨U,?_⟩
  intro p hp
  have hz : board M p = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [board,pack_bit,Nat.zero_testBit]
    by_cases hi : i < 25
    · rw [decide_eq_true hi,Bool.true_and,decide_eq_false_iff_not]
      intro hm
      apply hp
      refine mem_image.mpr ⟨(_,i),mem_product.mpr ⟨hm,mem_range.mpr hi⟩,?_⟩
      apply Prod.ext <;> dsimp <;> omega
    · rw [decide_eq_false hi,Bool.false_and]
  unfold west north
  rw [hz,empty_flows.1,empty_flows.2]
  decide

#print axioms east_eq
#print axioms south_eq
#print axioms support

end P14
