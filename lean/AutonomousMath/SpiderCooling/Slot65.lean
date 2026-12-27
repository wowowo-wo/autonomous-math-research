import Lane65
namespace Cooling65.Packing

variable {L R : Track} {r : Nat} (U : Route65 L R r) (d : Bool)

def pick65 (d : Bool) (t : Fin 3) : Fin 7 := (gapId65 d t).castSucc

def Slot65 (j k : Nat) (a : Fin 7) :=
  (a=6 ∧ j<r ∧ coord65 d (U.src j)≤k ∧ k<coord65 d (U.dest (j+1))) ∨
  (j≤r ∧ ∃ t : Fin 3, a=pick65 d t ∧
    chunkLo65 (lane65 d L R) (coord65 d (U.dest j)) t.val≤k ∧
    k<chunkHi65 (lane65 d L R) (coord65 d (stop65 U j)) t.val)

theorem destMono65 {i j : Nat} (lo : i≤j) (hi : j≤r) :
    coord65 d (U.dest i)≤coord65 d (U.dest j) := by
  induction j with
  | zero => simp [show i=0 by omega]
  | succ j ih =>
    by_cases eq : i=j+1
    · rw [eq];exact Nat.le_refl _
    have z := ih (by omega) (by omega)
    have t := laneStep65 U d hi
    have := t.2.1
    omega

theorem slotSpan65 {j k : Nat} {a : Fin 7} (p : Slot65 U d j k a) :
    j≤r ∧ coord65 d (U.dest j)≤k ∧ (j<r → k<coord65 d (U.dest (j+1))) := by
  rcases p with ⟨_,h,x,y⟩|⟨h,t,_,x,y⟩
  · exact ⟨Nat.le_of_lt h,Nat.le_trans (laneStep65 U d h).1 x,fun _ => y⟩
  obtain ⟨l,u⟩ := chunkInside65 x y
  refine ⟨h,l,?_⟩
  intro lt
  rw [stop65,ite_eq_left lt] at u
  exact Nat.lt_trans u (laneStep65 U d lt).2.1

theorem slotUnique65 {j v k : Nat} {a b : Fin 7}
    (p : Slot65 U d j k a) (q : Slot65 U d v k b) : j=v ∧ a=b := by
  obtain ⟨jr,jl,ju⟩ := slotSpan65 U d p
  obtain ⟨vr,vl,vu⟩ := slotSpan65 U d q
  have eq : j=v := by
    by_cases lt : j<v
    · have := destMono65 U d (i:=j+1) lt vr
      have := ju (by omega)
      omega
    by_cases gt : v<j
    · have := destMono65 U d (i:=v+1) gt jr
      have := vu (by omega)
      omega
    omega
  subst v
  refine ⟨rfl,?_⟩
  rcases p with ⟨rfl,h,x,y⟩|⟨_,t,rfl,x,y⟩ <;>
    rcases q with ⟨rfl,g,w,z⟩|⟨_,s,rfl,w,z⟩
  · rfl
  · have := (chunkInside65 w z).2
    rw [stop65,ite_eq_left h] at this
    omega
  · have := (chunkInside65 x y).2
    rw [stop65,ite_eq_left g] at this
    omega
  obtain ⟨m,u⟩ := uniqueChunk65 (lane65 d L R) _ _ k jl (chunkInside65 x y).2
  rw [(u t).mp ⟨x,y⟩,(u s).mp ⟨w,z⟩]

#print axioms slotUnique65
end Cooling65.Packing
