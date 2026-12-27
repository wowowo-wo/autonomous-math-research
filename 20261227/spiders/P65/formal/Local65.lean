import Region65
namespace Cooling65.Packing

variable {L R : Track} {r : Nat} (U : Route65 L R r)

def Local65 (e : Nat) (len : Nat → Nat) (ids : List Nat) (j : Nat) (a : Fin 7) (J : Plan) :=
  (∀ i∈ids, price e (J i)≤len i) ∧
  (∀ i∈ids, ∀ k∈ids, i≠k → Independent (J i) (J k)) ∧
  ∀ d v, region65 U d j a v ↔ ∃ i∈ids, v∈block (side65 d (J i))

theorem emptyLocal65 {e : Nat} {len : Nat → Nat} {ids : List Nat} {j : Nat} {a : Fin 7}
    (nil : ∀ d v, ¬region65 U d j a v) : ∃ J, Local65 U e len ids j a J := by
  refine ⟨fun _ => blank65,?_,?_,?_⟩
  · simp [price,blank65]
  · simp [Independent,Apart,blank65]
  intro d v
  simp [nil,side65,blank65,block]

def oneSide65 (x : Bool) (s : Seg) : Job := if x then ⟨⟨0,0⟩,s⟩ else ⟨s,⟨0,0⟩⟩

theorem oneMem65 (d x : Bool) (s : Seg) (v : Nat) :
    v∈block (side65 d (oneSide65 x s)) ↔ d=x ∧ v∈block s := by
  cases d <;> cases x <;> simp [side65,oneSide65,block]

variable {e : Nat} {len : Nat → Nat} {ids : List Nat} {j : Nat}

theorem gapLocal65 (hj : j≤r) (x : Bool) (t : Fin 3) (nd : ids.Nodup)
    (p : Steps e ((U.item e j).gap (gapId65 x t)).low (ids.map len)
      ((U.item e j).gap (gapId65 x t)).high) :
    ∃ J, Local65 U e len ids j (pick65 x t) J := by
  obtain ⟨s,f,o,c⟩ := stepsPlan65 nd p
  refine ⟨fun i => oneSide65 x (s i),?_,?_,?_⟩
  · intro i m
    have z := (f i m).2.2
    cases x <;> simp [oneSide65,price] <;> split <;> omega
  · intro i m k n ne
    have := o i m k n ne
    cases x <;> simp [oneSide65,Independent,Apart] <;> unfold Apart at this <;> omega
  intro d v
  rw [regionGap65 U d e hj x t]
  constructor
  · rintro ⟨rfl,l,h⟩
    obtain ⟨i,m,w⟩ := c v l h
    exact ⟨i,m,(oneMem65 _ _ _ _).mpr ⟨rfl,w⟩⟩
  rintro ⟨i,m,w⟩
  obtain ⟨eq,u⟩ := (oneMem65 _ _ _ _).mp w
  have z := blockMem.mp u
  exact ⟨eq,Nat.le_trans (f i m).1 z.1,Nat.lt_of_lt_of_le z.2 (f i m).2.1⟩

theorem splitLocal65 (need : (U.item e j).need=0 ∨ ∃ n∈ids.map len, (U.item e j).need≤n) :
    ∃ J, Local65 U e len ids j 6 J := by
  by_cases t : j<r
  · have eq : (U.item e j).need=price e (splitPiece65 U j) := by
      simp [Route65.item,t,splitJob,splitPiece65]
    rw [eq] at need
    have pos : 0<price e (splitPiece65 U j) := by
      have w := U.step j t
      have l := w.2.2.1.1
      have h := w.2.2.2.1
      have general (A : Job) (sp : Split A) : 0<price e A := by
        unfold Split at sp
        unfold price
        (repeat' split) <;> omega
      exact general _ ⟨Nat.sub_pos_of_lt l,Nat.sub_pos_of_lt h⟩
    obtain ⟨n,m,b⟩ := need.resolve_left (Nat.ne_of_gt pos)
    obtain ⟨i,mi,rfl⟩ := List.mem_map.mp m
    let J := fun k => if k=i then splitPiece65 U j else blank65
    refine ⟨J,?_,?_,?_⟩
    · intro k _
      unfold J;split
      · next z => rw [z];exact b
      simp [price,blank65]
    · intro k _ a _ ne
      unfold J
      (repeat' split) <;> first | omega | simp [Independent,Apart,blank65]
    intro d v
    rw [regionSplit65]
    constructor
    · rintro ⟨_,m⟩;exact ⟨i,mi,by simpa [J] using m⟩
    rintro ⟨k,_,w⟩
    unfold J at w
    split at w
    · exact ⟨t,w⟩
    simp [side65,blank65,block] at w
  exact emptyLocal65 U (fun d v z => t ((regionSplit65 U d).mp z).1)

#print axioms gapLocal65
#print axioms splitLocal65
end Cooling65.Packing
