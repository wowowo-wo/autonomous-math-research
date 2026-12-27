import R012Potential
namespace Strand
def mirror (r : Nat) := (List.range 9).foldl (fun a i =>
  a + if r.testBit ((i%3)*3 + i/3) then 2^i else 0) 0
def atWidth (r k : Nat) := screen r k true || screen (mirror r) k false
def acceptable (r : Nat) := r == 14 || r == 78 || !r.testBit 1 || r.testBit 4 ||
  (List.range 4).any (atWidth r)
set_option maxRecDepth 5000
set_option maxHeartbeats 0
theorem classified : (List.range 512).all acceptable = true := by native_decide
theorem beltChecked : check (boundary 78 7) false repeatable = true := by native_decide
end Strand
