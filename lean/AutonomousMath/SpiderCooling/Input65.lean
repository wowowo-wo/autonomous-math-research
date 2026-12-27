import Poly65
namespace Cooling65.Packing.Clock
open Cooling63

structure Input where
  arms : Array Nat
  positive : ∀ i (hi : i<arms.size), 0<arms[i]

def Input.tree (a : Input) : Spider where
  arms := a.arms.size
  len i := if i=0 then 0 else a.arms[i-1]?.getD 0
  pos := by
    intro i lo hi
    have p : i-1<a.arms.size := by omega
    simp only [ite_eq_right (Nat.ne_of_gt lo),Array.getElem?_eq_getElem p,Option.getD_some]
    exact a.positive _ p

def toInput (S : Spider) : Input where
  arms := Array.ofFn (fun i : Fin S.arms => S.len (i.val+1))
  positive := by
    intro i hi
    simp only [Array.size_ofFn] at hi
    simp only [Array.getElem_ofFn]
    exact S.pos (i+1) (by omega) hi

theorem toInput_eq (S : Spider) :
    (toInput S).tree.arms=S.arms ∧
    ∀ i, 0<i → i≤S.arms → (toInput S).tree.len i=S.len i := by
  refine ⟨by simp [Input.tree,toInput],?_⟩
  intro i hi hd
  have p : i-1<(toInput S).arms.size := by simp [toInput];omega
  simp only [Input.tree,ite_eq_right (Nat.ne_of_gt hi),Array.getElem?_eq_getElem p,Option.getD_some]
  simp [toInput,show i-1+1=i by omega]

theorem lengthBound (S : Spider) {i : Nat} (lo : 0<i) (hi : i≤S.arms) :
    S.len i<size65 S := by
  have m : i∈List.range' 1 S.arms := List.mem_range'_1.mpr ⟨lo,by omega⟩
  have t := ((List.perm_cons_erase m).map S.len).sum_nat
  simp only [List.map_cons,List.sum_cons] at t
  unfold size65 sum
  omega

theorem inputWords (a : Input) (i : Nat) : a.tree.len i<size65 a.tree := by
  have s := sizeArms65 a.tree
  by_cases u : i=0
  · have w : a.tree.len i=0 := by simp [Input.tree,u]
    omega
  by_cases v : i≤a.tree.arms
  · exact lengthBound _ (by omega) v
  have w : a.arms.size≤i-1 := by change ¬i≤a.arms.size at v;omega
  have z : a.tree.len i=0 := by simp [Input.tree,u,Array.getElem?_eq_none w]
  omega

def compute (a : Input) := maximum a.tree
def decideInput (a : Input) := threshold a.tree

theorem solution :
    Poly maxPoly ∧ Poly decPoly ∧ ∀ a : Input,
      (∃ w, Plays (Near a.tree) (compute a).1 w) ∧ AtMost (Near a.tree) (compute a).1 ∧
      (compute a).2 ≤ maxPoly (size65 a.tree) ∧
      ∀ q, ((decideInput a q).1=true ↔ ∃ w, Plays (Near a.tree) q w) ∧
        (decideInput a q).2 ≤ decPoly (size65 a.tree) :=
  ⟨maxPolynomial,decPolynomial,fun a => ⟨(maximumSpec a.tree).1,
      (maximumSpec a.tree).2.1,(maximumSpec a.tree).2.2,thresholdSpec a.tree⟩⟩

#print axioms toInput_eq
#print axioms inputWords
#print axioms solution
end Cooling65.Packing.Clock
