import Correct65
import Budget65
namespace Cooling65.Packing
open Cooling63

variable (S : Spider)

def vertices65 := (0,0)::(List.range' 1 S.arms).flatMap fun a =>
  (List.range' 1 (S.len a)).map (fun x => (a,x))

theorem verticesSize65 : (vertices65 S).length=size65 S := by
  have aux (l : List Nat) : (l.flatMap fun a =>
      (List.range' 1 (S.len a)).map (fun x => (a,x))).length=sum l S.len := by
    induction l with
    | nil => rfl
    | cons _ _ ih =>
      rw [List.flatMap_cons,List.length_append,ih]
      simp [sum]
  rw [vertices65,List.length_cons,aux,size65,Nat.add_comm]

theorem vertexList65 (v : Point S) : v.val∈vertices65 S := by
  obtain ⟨⟨a,x⟩,bd,p⟩ := v
  change a≤S.arms at bd
  change (a=0 ∧ x=0) ∨ (a>0 ∧ x>0 ∧ x≤S.len a) at p
  rcases p with ⟨rfl,rfl⟩|⟨u,w,z⟩
  · exact List.mem_cons_self
  apply List.mem_cons_of_mem
  exact List.mem_flatMap.mpr ⟨a,List.mem_range'_1.mpr ⟨u,by omega⟩,
    List.mem_map.mpr ⟨x,List.mem_range'_1.mpr ⟨w,by omega⟩,rfl⟩⟩

theorem vertexBound65 : CoverBound (V:=Point S) (size65 S) := by
  rw [←verticesSize65]
  refine ⟨fun v => (vertices65 S).idxOf v.val,fun v => List.idxOf_lt_length_of_mem (vertexList65 S v),?_⟩
  intro v w eq
  have l := List.getElem_idxOf (List.idxOf_lt_length_of_mem (vertexList65 S v))
  have r := List.getElem_idxOf (List.idxOf_lt_length_of_mem (vertexList65 S w))
  apply Subtype.ext
  have z := congrArg (fun i : Nat => (vertices65 S)[i]?) eq
  change (vertices65 S)[(vertices65 S).idxOf v.val]?=(vertices65 S)[(vertices65 S).idxOf w.val]? at z
  rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem (vertexList65 S v)),
    List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem (vertexList65 S w)),l,r] at z
  exact Option.some.inj z

theorem limit65 {q : Nat} {f : Nat → Point S} (p : Plays (Near S) q f) : q≤size65 S := by
  apply pigeon (vertexBound65 S) f
  have w := (plays_iff (metric S) q f).mp p
  have dif (i j : Nat) (lt : i<j) (u : j<q) (same : f i=f j) : False := by
    have := w i j lt u
    rw [(zero S _ _).mpr same.symm] at this
    omega
  intro i j hi hj eq
  by_cases t : i<j
  · exact False.elim (dif _ _ t hj eq)
  by_cases u : j<i
  · exact False.elim (dif _ _ u hi eq.symm)
  omega

def decide65 (q : Nat) : Bool :=
  if q>size65 S then false else if q≤2 then run S q else sweep65 S (q-2)

theorem decideCorrect65 (q : Nat) : decide65 S q=true ↔ ∃ f, Plays (Near S) q f := by
  unfold decide65
  split
  · exact iff_of_false (by decide) (by rintro ⟨f,p⟩;have := limit65 S p;omega)
  split
  · exact run_iff S q
  have w := sweepCorrect65 (S:=S) (h:=q-2) (by omega)
  rw [Nat.sub_add_cancel (by omega : 2≤q)] at w
  exact w

def maxRounds65 : Nat → Nat
  | 0 => 0
  | n+1 => if decide65 S (n+1) then n+1 else maxRounds65 n

def cooling65 := maxRounds65 S (size65 S)

theorem maxSpec65 (n : Nat) :
    (∃ f, Plays (Near S) (maxRounds65 S n) f) ∧
    ∀ q, q≤n → ∀ f, Plays (Near S) q f → q≤maxRounds65 S n := by
  induction n with
  | zero =>
    rw [maxRounds65]
    exact ⟨⟨fun _ => center S,by simp [Plays]⟩,fun _ h _ _ => h⟩
  | succ n ih =>
    rw [maxRounds65]
    split
    · next t => exact ⟨(decideCorrect65 S _).mp t,fun _ h _ _ => h⟩
    next t =>
      refine ⟨ih.1,?_⟩
      intro q bd f p
      have ne : q≠n+1 := by
        intro e;subst q
        exact t ((decideCorrect65 S _).mpr ⟨f,p⟩)
      exact ih.2 q (by omega) f p

theorem coolingCorrect65 : (∃ f, Plays (Near S) (cooling65 S) f) ∧ AtMost (Near S) (cooling65 S) :=
  ⟨(maxSpec65 S _).1,fun q f p => (maxSpec65 S _).2 q (limit65 S p) f p⟩

#print axioms decideCorrect65
#print axioms coolingCorrect65
end Cooling65.Packing
