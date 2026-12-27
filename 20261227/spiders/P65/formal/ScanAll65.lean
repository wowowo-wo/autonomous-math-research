import Scan65
namespace Cooling65.Packing

variable {S : Spider} {h : Nat} {b : Book S h}

def measuredCheck65 (F : Frame b) (r : Nat) :=
  let N := cap65 S h
  let M := factory F.L.track F.R.track b.e N
  let xs := lengths65 b
  let fuel := r+1+xs.length+1
  let T := measured65 M b.e (r+1) N xs fuel
  let u := scan65 T.1 (idx N ⟨fuel,0,(0,0),xs.length,fun _ => empty⟩)
  (u.1,T.2+u.2)

theorem checkEq65 (F : Frame b) (r : Nat) : (measuredCheck65 F r).1=checkFrame65 F r := by
  simp only [measuredCheck65,measuredEq65,(scanSpec65 _ _).1]
  rfl

def scanBudget65 (n : Nat) :=
  let D := (4*n+1)^57
  (4*n)*(D*(((4*n+1)^4+29)*(D+1)))+(D+1)

theorem checkScans65 (F : Frame b) {r : Nat} (hr : r≤S.arms) (hh : h≤size65 S) :
    (measuredCheck65 F r).2≤scanBudget65 (size65 S) := by
  have n : cap65 S h≤4*size65 S := by have := sizeArms65 S;unfold cap65;omega
  have fuel := Nat.le_trans (fuelBound65 b hr) n
  have add := Nat.add_le_add_right n 1
  have pow := Nat.pow_le_pow_left add 57
  have last := Nat.add_le_add_right pow 1
  simp only [measuredCheck65,scanBudget65]
  apply Nat.add_le_add
  · exact Nat.le_trans (measuredBound65 _ _ _ _ _ _ _) (Nat.mul_le_mul fuel
      (Nat.mul_le_mul pow (Nat.mul_le_mul (Nat.add_le_add_right (Nat.pow_le_pow_left add 4) 29) last)))
  apply Nat.le_trans (scanSpec65 _ _).2
  rw [measuredEq65,build,layerSize]
  exact last

def scanTotal65 (S : Spider) (h : Nat) :=
  chargeAll65 (books S h) fun b =>
    chargeAll65 (frames b) fun F =>
      chargeAll65 (List.range (S.arms+1)) (fun r => (measuredCheck65 F r).2)

def scanPoly65 (n : Nat) :=
  ((n+1)*(2*(n*n))) * ((n+1)^8 * (n * scanBudget65 n))

theorem scanTotalBound65 (hh : h≤size65 S) : scanTotal65 S h≤scanPoly65 (size65 S) := by
  have d := sizeArms65 S
  have t := Nat.add_le_add_right hh 1
  unfold scanTotal65 scanPoly65
  refine Nat.le_trans (sumBound65 _ _ _ ?_) (Nat.mul_le_mul
    (Nat.le_trans (bookCount S h) (Nat.mul_le_mul t
      (Nat.mul_le_mul_left 2 (Nat.mul_le_mul d d)))) (Nat.le_refl _))
  intro b _
  refine Nat.le_trans (sumBound65 _ _ _ ?_) (Nat.mul_le_mul
    (Nat.le_trans (frameCount b) (Nat.pow_le_pow_left t 8)) (Nat.le_refl _))
  intro F _
  refine Nat.le_trans (sumBound65 _ _ _ ?_) (Nat.mul_le_mul
    (by rw [List.length_range];exact d) (Nat.le_refl _))
  intro r v
  exact checkScans65 F (List.mem_range.mp v |> Nat.le_of_lt_succ) hh

#print axioms checkEq65
#print axioms scanTotalBound65
end Cooling65.Packing
