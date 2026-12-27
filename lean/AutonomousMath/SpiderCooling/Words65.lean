import Input65
namespace Cooling65.Packing.Clock

theorem digitBound (N k v : Nat) : digit N k v≤N := by
  induction k generalizing v with
  | zero => exact Nat.le_of_lt_succ (Nat.mod_lt v (Nat.succ_pos _))
  | succ k ih => exact ih _

theorem decodeBound (N v : Nat) :
    let x := unpack N v
    x.fuel≤N ∧ x.k≤N ∧ x.p.1≤N ∧ x.p.2≤N ∧ x.remaining≤N ∧ ∀ i, Small N (x.S i) := by
  refine ⟨digitBound _ _ _,digitBound _ _ _,digitBound _ _ _,digitBound _ _ _,digitBound _ _ _,?_⟩
  intro i
  simp only [unpack]
  split
  · exact ⟨digitBound _ _ _,fun _ => ⟨digitBound _ _ _,digitBound _ _ _⟩⟩
  exact ⟨Nat.zero_le _,fun _ => ⟨Nat.zero_le _,Nat.zero_le _⟩⟩

theorem rawRank (H : Holes) (i : Nat) : H.track.rank i≤i+1+H.n := by
  have u := H.order
  have v := H.limit
  unfold Seg.stop at u v
  change H.index i ≤ _
  unfold Holes.index
  (repeat' split) <;> omega

theorem rawPrice (n e : Nat) (j : Job) (be : e≤1)
    (x : j.l.x≤2*n+1) (y : j.r.x≤2*n+1) (a : j.l.w≤n) (b : j.r.w≤n) :
    price e j≤11*n+5 := by
  unfold price Seg.stop
  (repeat' split) <;> omega

theorem splitCost (H K : Holes) (n e : Nat) (be : e≤1)
    (l : H.n≤n) (r : K.n≤n) (p x y : Pos)
    (x1 : x.1≤n) (x2 : x.2≤n) (y1 : y.1≤n) (y2 : y.2≤n) :
    (splitJob H.track K.track e p x y).need≤11*n+5 := by
  have := rawRank H x.1
  have := rawRank K x.2
  apply rawPrice n e _ be <;> simp only [seg] <;> omega

theorem reservedCost {S : Spider} {h : Nat} (b : Book S h) (n i : Nat)
    (bh : h≤n) (j : Job) (x : j.l.x≤n) (y : j.r.x≤n)
    (a : j.l.w≤n) (w : j.r.w≤n) : b.problem.cost i j≤11*n+5 := by
  have t := b.cut
  have v := b.bit
  change charge b.c b.e h (copies b.x b.y i) j≤_
  have k : copies b.x b.y i≤2 := by
    unfold copies;(repeat' split) <;> omega
  unfold charge
  split
  · exact rawPrice n _ _ v (by omega) (by omega) a w
  split
  · unfold floorAt axis;omega
  unfold charge.CostRaw floorAt axis LeftTime delta Seg.stop;omega

def addressPoly (n : Nat) := (4*n+1)^57

theorem addressBound {S : Spider} {h : Nat} (hh : h≤size65 S) (x : State) :
    idx (cap65 S h) x<addressPoly (size65 S) := by
  have := sizeArms65 S
  apply Nat.lt_of_lt_of_le (idxBound _ _)
  exact Nat.pow_le_pow_left (by unfold cap65;omega) _

theorem addresses : Poly addressPoly := .pow 57 (.add (.mul (.const 4) .var) (.const 1))

#print axioms decodeBound
#print axioms splitCost
#print axioms reservedCost
#print axioms addressBound
end Cooling65.Packing.Clock
