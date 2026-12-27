import Meter65
namespace Cooling65.Packing.Clock

variable (L R : Track) (e r N : Nat)

def candidate (p : Pos) (v : Nat) := option L R e N p
    (digit N 0 v,digit N 1 v) (digit N 2 v,digit N 3 v)

def fixedTail : Factory := ⟨fun _ => [],fun p => decide (p=lastPos L R)⟩

def generate (x : State) (xs : List Nat) : Meter (List Query65) :=
  let n := (N+1)^4
  let f := choose (candidate L R e N x.p) (List.range n)
  let a := xs.length
  let q := visit (fun z : Group × Pos =>
    (if x.k<r ∧ Done (x.S 3) then ask65 N ⟨x.fuel-1,x.k+1,z.2,a,pushFront z.1 x.S⟩
      else .inl false,1)) f.1
  let t := row65 (fixedTail L R) e r N x.fuel x.k x.p xs x.S
  (if x.fuel=0 then [] else q.1++t,
    (n+1)+f.2+(a+1)+q.2+(q.1.length+1)+30*(a+1)+32)

theorem generateEq (x : State) (xs : List Nat) :
    (generate L R e r N x xs).1=row65 (factory L R e N) e r N x.fuel x.k x.p xs x.S := by
  simp only [generate,visitEq,(chooseSpec _ _).1]
  cases x.fuel <;> simp [row65.eq_def,fixedTail,factory,choices]
  rfl

theorem generateTime (x : State) (xs : List Nat) :
    (generate L R e r N x xs).2 ≤ 5*(N+1)^4+31*xs.length+69 := by
  have len : (choose (candidate L R e N x.p) (List.range ((N+1)^4))).1.length≤(N+1)^4 := by
    rw [(chooseSpec _ _).1]
    exact Nat.le_trans (List.length_filterMap_le _ _) (Nat.le_of_eq List.length_range)
  simp only [generate,visitEq,List.length_map,(chooseSpec _ _).2,List.length_range]
  generalize f : (fun z : Group × Pos =>
    (if x.k<r ∧ Done (x.S 3) then ask65 N ⟨x.fuel-1,x.k+1,z.2,xs.length,pushFront z.1 x.S⟩
      else .inl false,1)) = g
  have c := visitTime g (choose (candidate L R e N x.p) (List.range ((N+1)^4))).1 1
    (by intro i _;rw [←f];exact Nat.le_refl 1)
  omega

def evalOne (T : List Bool) : Query65 → Meter Bool
  | .inl b => (b,1)
  | .inr i => let u := scan65 T i; (u.1,u.2+1)

theorem evalOneEq (T : List Bool) (q : Query65) : (evalOne T q).1=fetch65 T q := by
  cases q <;> simp [evalOne,fetch65,scanSpec65]

theorem evalOneTime (T : List Bool) (q : Query65) : (evalOne T q).2≤T.length+2 := by
  cases q with
  | inl b => simp [evalOne]
  | inr i => exact Nat.add_le_add_right (scanSpec65 T i).2 1

def cellCost (xs : List Nat) (T : List Bool) (i : Nat) : Meter Bool :=
  let x := unpack N i
  let first := suffix xs x.remaining
  let row := generate L R e r N x first.1
  let ans := test (evalOne T) row.1
  (ans.1,1+first.2+row.2+ans.2)

theorem cellEq (xs : List Nat) (T : List Bool) (i : Nat) :
    (cellCost L R e r N xs T i).1=
    (let x := unpack N i
     update (factory L R e N) e r (tableRead N T) x.fuel x.k x.p
       (xs.drop (xs.length-x.remaining)) x.S) := by
  simp only [cellCost,testEq,evalOneEq,generateEq,rowEq65,suffix]

def cellPoly (B : Nat) :=
  5*(B+1)^4+33*B+73+((B+1)^4+29)*((B+1)^57+3)

theorem cellTime {B : Nat} {xs : List Nat} {T : List Bool} (i : Nat)
    (bn : N≤B) (bx : xs.length≤B) (bt : T.length≤(B+1)^57) :
    (cellCost L R e r N xs T i).2≤cellPoly B := by
  let x := unpack N i
  let u := suffix xs x.remaining
  let z := generate L R e r N x u.1
  have u1 : u.1.length≤xs.length := by simp [u,suffix]
  have u2 : u.2≤2*xs.length+2 := suffixTime _ _
  have z1 : z.1.length≤(N+1)^4+29 := by
    unfold z
    rw [generateEq]
    exact Nat.le_trans (rowWidth65 _ _ _ _ _ _ _ _ _) (requests _)
  have z2 : z.2≤5*(N+1)^4+31*u.1.length+69 := generateTime _ _ _ _ _ _ _
  have p := Nat.pow_le_pow_left (Nat.add_le_add_right bn 1) 4
  have time := testTime (evalOne T) z.1 (T.length+2) (fun q _ => evalOneTime T q)
  have mul := Nat.mul_le_mul (Nat.le_trans z1 (Nat.add_le_add_right p 29))
    (show T.length+2+1≤(B+1)^57+3 by omega)
  change 1+u.2+z.2+(test (evalOne T) z.1).2≤_
  unfold cellPoly
  omega

#print axioms cellTime
#print axioms cellEq
end Cooling65.Packing.Clock
