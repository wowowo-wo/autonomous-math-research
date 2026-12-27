import ClockRow65
namespace Cooling65.Packing.Clock

variable (L R : Track) (e r N : Nat) (xs : List Nat)

def layer (T : List Bool) : Meter (List Bool) :=
  let cells := (N+1)^57
  let v := visit (cellCost L R e r N xs T) (List.range cells)
  (v.1,cells+1+v.2)

theorem layerEq (T : List Bool) :
    (layer L R e r N xs T).1=fill (factory L R e N) e r N xs T := by
  simp only [layer,visitEq,cellEq,fill,tab]

def layerPoly (B : Nat) := (B+1)^57+1+((B+1)^57*(cellPoly B+1)+1)

theorem layerTime {B : Nat} {T : List Bool} (bn : N≤B) (bx : xs.length≤B) (bt : T.length≤(B+1)^57) :
    (layer L R e r N xs T).2≤layerPoly B := by
  have p := Nat.pow_le_pow_left (Nat.add_le_add_right bn 1) 57
  apply Nat.add_le_add (Nat.add_le_add_right p 1)
  apply Nat.le_trans (visitTime _ _ (cellPoly B) (fun i _ => cellTime _ _ _ _ _ i bn bx bt))
  rw [List.length_range]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ p) 1

def layers : Nat → Meter (List Bool)
  | 0 => ([],1)
  | m+1 =>
    let prev := layers m
    let v := layer L R e r N xs prev.1
    (v.1,prev.2+v.2+1)

theorem layersEq (m : Nat) :
    (layers L R e r N xs m).1=build (factory L R e N) e r N xs m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [layers,layerEq,ih,build]

theorem layersTime {B : Nat} (bn : N≤B) (bx : xs.length≤B) (m : Nat) :
    (layers L R e r N xs m).1.length≤(B+1)^57 ∧
      (layers L R e r N xs m).2≤m*(layerPoly B+1)+1 := by
  induction m with
  | zero => simp [layers]
  | succ m ih =>
    constructor
    · rw [layersEq,build,layerSize]
      exact Nat.pow_le_pow_left (Nat.add_le_add_right bn 1) 57
    have := layerTime L R e r N xs bn bx ih.1
    simp only [layers,Nat.succ_mul]
    omega

def dp : Meter Bool :=
  let a := xs.length
  let m := r+a+1
  let g := layers L R e r N xs m
  let out := scan65 g.1 (idx N ⟨m,0,(0,0),a,fun _ => empty⟩)
  (out.1,a+2+g.2+out.2)

theorem dpEq : (dp L R e r N xs).1=solve L R e r N xs := by
  simp only [dp,layersEq,(scanSpec65 _ _).1];rfl

def dpPoly (B : Nat) := B+2+(B*(layerPoly B+1)+1)+((B+1)^57+1)

theorem dpTime {B : Nat} (bn : N≤B) (fuel : r+xs.length+1≤N) :
    (dp L R e r N xs).2≤dpPoly B := by
  have h := layersTime L R e r N xs bn (by omega) (r+xs.length+1)
  simp only [dp,dpPoly]
  apply Nat.add_le_add
  · apply Nat.add_le_add (by omega)
    exact Nat.le_trans h.2 (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_trans fuel bn)) 1)
  exact Nat.le_trans (scanSpec65 _ _).2 (Nat.add_le_add_right h.1 1)

variable {S : Spider} {h : Nat} (b : Book S h)

def prepare : Meter (List Nat) :=
  let raw := choose (fun i => if b.x≠i ∧ b.y≠i then some (S.len i) else none) b.problem.ids
  let v := order raw.1
  (v.1,S.arms+1+raw.2+v.2)

theorem prepareRaw :
    (choose (fun i => if b.x≠i ∧ b.y≠i then some (S.len i) else none) b.problem.ids).1=
      (others65 b).map S.len := by
  rw [(chooseSpec _ _).1,others65]
  generalize b.problem.ids=l
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases t : b.x≠a ∧ b.y≠a <;> simp [t,ih]

theorem prepareEq : (prepare b).1=lengths65 b := by
  simp only [prepare,prepareRaw,(orderSpec _).1,lengths65]

def prepPoly (n : Nat) := n+1+(n+1)+(n*(n+2)+1)

theorem prepareTime : (prepare b).2≤prepPoly (size65 S) := by
  have u := sizeArms65 S
  have v := lengthsBound65 b
  unfold lengths65 at v
  rw [(sortedPerm _).length_eq] at v
  have d : b.problem.ids.length=S.arms := List.length_range'
  simp only [prepare,prepareRaw,(chooseSpec _ _).2,d,prepPoly]
  apply Nat.add_le_add (by omega)
  apply Nat.le_trans (orderSpec _).2
  exact Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) 1

#print axioms dpEq
#print axioms dpTime
#print axioms prepareEq
#print axioms prepareTime
end Cooling65.Packing.Clock
