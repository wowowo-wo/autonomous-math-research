import ClockMax65
namespace Cooling65.Packing.Clock
open Cooling63

inductive Poly : (Nat → Nat) → Prop
  | var : Poly (fun n => n)
  | const (c : Nat) : Poly (fun _ => c)
  | add {f g} : Poly f → Poly g → Poly (fun n => f n + g n)
  | mul {f g} : Poly f → Poly g → Poly (fun n => f n * g n)
  | pow {f} (k : Nat) : Poly f → Poly (fun n => (f n)^k)

theorem polyLoop {f g : Nat → Nat} (a : Poly f) (b : Poly g) :
    Poly (fun n => loopPoly (f n) (g n)) :=
  .add (.add a (.const 1)) (.add (.mul a (.add b (.const 1))) (.const 1))

theorem polyCell {f : Nat → Nat} (a : Poly f) : Poly (fun n => cellPoly (f n)) := by
  have v := Poly.add a (.const 1)
  exact .add (.add (.add (.mul (.const 5) (.pow 4 v)) (.mul (.const 33) a)) (.const 73))
    (.mul (.add (.pow 4 v) (.const 29)) (.add (.pow 57 v) (.const 3)))

theorem polyDP {f : Nat → Nat} (a : Poly f) : Poly (fun n => dpPoly (f n)) := by
  have w := Poly.pow 57 (.add a (.const 1))
  have layer : Poly (fun n => layerPoly (f n)) :=
    .add (.add w (.const 1)) (.add (.mul w (.add (polyCell a) (.const 1))) (.const 1))
  exact .add (.add (.add a (.const 2)) (.add (.mul a (.add layer (.const 1))) (.const 1)))
    (.add w (.const 1))

theorem polySweep : Poly sweepPoly := by
  have s := Poly.add .var (.const 1)
  have prep : Poly prepPoly := .add (.add s s) (.add (.mul .var (.add .var (.const 2))) (.const 1))
  have f : Poly framePoly := .add (polyLoop .var (polyDP (.mul (.const 4) .var))) (.const 1)
  have b : Poly bookPoly := .add (.add prep (polyLoop (.pow 8 s) f)) (.const 1)
  exact polyLoop (.pow 4 s) b

-- Read lengths once in arm order. The center adds one vertex.
def readSize (S : Spider) : List Nat → Meter Nat
  | [] => (1,1)
  | i::l => let t := readSize S l; (S.len i+t.1,t.2+1)

theorem sizeSpec (S : Spider) (l : List Nat) :
    (readSize S l).1=1+sum l S.len ∧ (readSize S l).2=l.length+1 := by
  induction l with
  | nil => simp [readSize,sum]
  | cons i l ih =>
    unfold sum at *
    simp only [readSize,ih.1,ih.2,List.map_cons,List.sum_cons,List.length_cons]
    exact ⟨by omega,trivial⟩

def inputSize (S : Spider) : Meter Nat :=
  let t := readSize S (List.range' 1 S.arms)
  (t.1,S.arms+1+t.2)

theorem inputSpec (S : Spider) :
    (inputSize S).1=size65 S ∧ (inputSize S).2≤2*size65 S := by
  have a := sizeArms65 S
  simp only [inputSize,(sizeSpec _ _).1,(sizeSpec _ _).2,List.length_range']
  exact ⟨rfl,by omega⟩

def maximum (S : Spider) : Meter Nat :=
  let n := inputSize S
  let t := rounds S n.1 n.1
  (t.1,n.2+t.2+1)

def threshold (S : Spider) (q : Nat) : Meter Bool :=
  let n := inputSize S
  let t := decision S n.1 q
  (t.1,n.2+t.2+1)

def maxPoly (n : Nat) := 2*n+(n*(sweepPoly n+2)+1)+1
def decPoly (n : Nat) := 2*n+(sweepPoly n+1)+1

theorem maxPolynomial : Poly maxPoly :=
  .add (.add (.mul (.const 2) .var)
    (.add (.mul .var (.add polySweep (.const 2))) (.const 1))) (.const 1)

theorem decPolynomial : Poly decPoly :=
  .add (.add (.mul (.const 2) .var) (.add polySweep (.const 1))) (.const 1)

theorem maximumSpec (S : Spider) :
    (∃ f, Plays (Near S) (maximum S).1 f) ∧ AtMost (Near S) (maximum S).1 ∧
    (maximum S).2≤maxPoly (size65 S) := by
  have v := coolingCorrect65 S
  simp only [maximum,(inputSpec S).1,roundsEq]
  exact ⟨v.1,v.2,Nat.add_le_add_right (Nat.add_le_add (inputSpec S).2 (roundsTime _ _)) 1⟩

theorem thresholdSpec (S : Spider) (q : Nat) :
    ((threshold S q).1=true ↔ ∃ f, Plays (Near S) q f) ∧
    (threshold S q).2≤decPoly (size65 S) := by
  simp only [threshold,(inputSpec S).1,decisionEq]
  exact ⟨decideCorrect65 S q,Nat.add_le_add_right (Nat.add_le_add (inputSpec S).2 (decisionTime _ _)) 1⟩

#print axioms maximumSpec
#print axioms thresholdSpec
#print axioms maxPolynomial
#print axioms decPolynomial
end Cooling65.Packing.Clock
