import Summary65
namespace Cooling65.Packing
open Cooling63

structure Book (S : Spider) (h : Nat) where
  c : Nat
  e : Nat
  x : Nat
  y : Nat
  bit : e≤1
  cut : c≤h
  span : c+1-e≤h
  bx : x≤S.arms
  by' : y≤S.arms
  special : x=0 ∨ y=0 → c=h ∧ e=1
  distinct : x≠0 ∨ y≠0

variable {S : Spider} {h : Nat}

def Book.problem (b : Book S h) : Instance where
  ids := List.range' 1 S.arms
  nd := List.nodup_range'
  left := b.c+1-b.e
  right := h-(b.c+1)
  e := b.e
  len := S.len
  cost i := charge b.c b.e h (copies b.x b.y i)
  monotone _ := charge_mono _ _ _ _ b.cut

theorem bookId (b : Book S h) (i : Nat) :
    i∈b.problem.ids ↔ 0<i ∧ i≤S.arms := by
  simp only [Book.problem,List.mem_range',Nat.one_mul]
  constructor
  · rintro ⟨k,u,v⟩; omega
  intro a
  exact ⟨i-1,by omega,by omega⟩

theorem ordinary (b : Book S h) {i : Nat} (x : b.x≠i) (y : b.y≠i) :
    Regular b.problem i := by
  intro j
  simp [Book.problem,copies,x,y,charge]

theorem playBook (big : 1≤h) (f : Nat → Point S) (play : Plays (Near S) (h+2) f) :
    ∃ b : Book S h, ∃ J, Legal b.problem J := by
  obtain ⟨c,e,cut,bit,mark,lower⟩ := canonical S (h+2) (by omega) f play
  let g := fun i => A S (f i)
  let d := if c=h then 1 else e
  have db : d≤1 := by unfold d;split <;> omega
  have span : c+1-d≤h := by unfold d;split <;> omega
  have stop : c≤h := by omega
  have B (i : Nat) : g i ≤ S.arms := (valid S _).1
  have marks (i : Nat) (iq : i<h+2) (z : g i=0) : e=1 ∧ stamp (h+2) i=c := by
    rcases mark i iq with u|u
    · exact u.mp z
    exact ⟨u.1,u.2.1⟩
  have special : g h=0 ∨ g (h+1)=0 → c=h ∧ d=1 := by
    intro s
    rcases s with x|y
    · have m := (marks h (by omega) x).2
      unfold stamp at m;unfold d;split <;> omega
    · have m := (marks (h+1) (by omega) y).2
      unfold stamp at m;unfold d;split <;> omega
  have wi := (plays_iff (metric S) _ _).mp play
  have distinct : g h≠0 ∨ g (h+1)≠0 := by
    have z := (allPairs S _ f).mp wi h (by omega) (h+1) (by omega) (by omega)
    have a := valid S (f h)
    have b := valid S (f (h+1))
    unfold g
    unfold Valid at a b
    unfold D delta at z
    split at z <;> omega
  let b : Book S h := ⟨c,d,g h,g (h+1),db,stop,span,B _,B _,special,distinct⟩
  have s : TimeSplit h c d g := by
    refine ⟨db,stop,span,?_⟩
    intro u v
    have r := mark c (by omega)
    have t : e=1 := by unfold d at u;split at u <;> omega
    unfold g;unfold stamp at r;omega
  have floor (i : Nat) (iq : i<h+2) (a : 0<g i) :
      floorAt (axis c d) (stamp (h+2) i) ≤ X S (f i) := by
    have z := lower i iq a
    unfold floorAt axis stamp at z ⊢
    unfold d;split <;> omega
  have good (i : Nat) (t : i<h) (away : i<c+1-d ∨ c<i) : g i∈b.problem.ids := by
    rw [bookId]
    refine ⟨?_,B i⟩
    by_cases z : g i=0
    · obtain ⟨r,w⟩ := marks i (by omega) z
      unfold stamp at w
      unfold d at away;split at away <;> omega
    omega
  let L := leftCol c d g
  let R := rightCol h c g
  refine ⟨b,both L R,intervalize b.problem L R rfl rfl ?_ ?_ ?_⟩
  · intro i hi
    change i<c+1-d at hi
    change g (c+1-d-1-i)∈_
    apply good <;> omega
  · intro i hi
    change i<h-(c+1) at hi
    change g (c+1+i)∈_
    apply good <;> omega
  intro a ha
  obtain ⟨pos,bd⟩ := (bookId b a).mp ha
  change charge c d h (copies (g h) (g (h+1)) a) (rawPair h c d g a) ≤ S.len a
  rw [← exactCharge s pos]
  apply (feasible _ _ _ _ (mono _) (nd _ g a)).mp
  refine ⟨fun i => X S (f i),?_,?_⟩
  · intro i hi
    obtain ⟨iq,r⟩ := (mem _ g a i).mp hi
    subst a
    have := valid S (f i)
    unfold Valid at this
    exact ⟨floor i iq pos,show X S (f i) ≤ S.len (A S (f i)) by unfold g at pos;omega⟩
  intro i hi j hj ne
  obtain ⟨iq,r⟩ := (mem _ g a i).mp hi
  obtain ⟨jq,t⟩ := (mem _ g a j).mp hj
  have w := (allPairs S _ f).mp wi i iq j jq ne
  unfold g at r t
  rw [D,ite_eq_left (r.trans t.symm)] at w
  exact w
#print axioms playBook
end Cooling65.Packing
