import Factory
namespace Cooling65.Packing

structure Holes where
  n : Nat
  a : Seg
  b : Seg
  order : a.stop ≤ b.x
  limit : b.stop ≤ n

namespace Holes
variable (H : Holes)

def index (i : Nat) :=
  if i<H.a.x then i+1 else if i<H.b.x-H.a.w then i+1+H.a.w else i+1+H.a.w+H.b.w

def track : Track where
  n := H.n-H.a.w-H.b.w
  rank := H.index
  cut1 := H.a.x
  cut2 := H.b.x-H.a.w
  ordered := by
    have u := H.order
    have v := H.limit
    unfold Seg.stop at *
    omega
  positive := by intro i _;unfold index;(repeat' split) <;> omega
  strict := by intro i j ij _;unfold index;(repeat' split) <;> omega
  unit := by intro i _ _ _;unfold index;(repeat' split) <;> omega

def free (x : Nat) := x<H.n ∧ (x<H.a.x ∨ H.a.stop≤x) ∧ (x<H.b.x ∨ H.b.stop≤x)

theorem exactRanks (x : Nat) :
    (∃ i, i<H.track.n ∧ H.track.rank i=x+1) ↔ H.free x := by
  have u := H.order
  have v := H.limit
  unfold free track
  simp only
  unfold Seg.stop at *
  constructor
  · rintro ⟨i,hi,eq⟩
    unfold index at eq
    split at eq
    · omega
    split at eq <;> omega
  intro hx
  by_cases e : x<H.a.x
  · exact ⟨x,by omega,by simp [index,e]⟩
  by_cases t : x<H.b.x
  · refine ⟨x-H.a.w,by omega,?_⟩
    unfold index
    (repeat' split) <;> omega
  refine ⟨x-H.a.w-H.b.w,by omega,?_⟩
  unfold index
  (repeat' split) <;> omega

theorem rankBound {i : Nat} (hi : i<H.track.n) : H.track.rank i ≤ H.n := by
  have := H.track.positive i hi
  have p := ((H.exactRanks (H.track.rank i-1)).mp ⟨i,hi,by omega⟩).1
  omega

end Holes
#print axioms Holes.exactRanks
end Cooling65.Packing
