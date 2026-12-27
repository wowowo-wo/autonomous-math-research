import Undo65
namespace Cooling65.Packing

variable {L R : Track} {r : Nat} (U : Route65 L R r) (d : Bool)

def region65 (j : Nat) (a : Fin 7) (v : Nat) :=
  ∃ k, k<(lane65 d L R).n ∧ (lane65 d L R).rank k=v+1 ∧ Slot65 U d j k a

theorem regionUnique65 {i j v : Nat} {a b : Fin 7}
    (x : region65 U d i a v) (y : region65 U d j b v) : i=j ∧ a=b := by
  obtain ⟨k,u,p,s⟩ := x
  obtain ⟨l,w,q,t⟩ := y
  have h := indexUnique65 u w (p.trans q.symm)
  subst l;exact slotUnique65 U d s t

theorem slotFull65 {k : Nat} (hk : k<(lane65 d L R).n) :
    ∃ j a, j≤r ∧ Slot65 U d j k a := by
  suffices g : ∀ i, i≤r → coord65 d (U.dest i)≤k → ∃ j a, j≤r ∧ Slot65 U d j k a by
    exact g 0 (Nat.zero_le _) (by rw [U.first];cases d <;> exact Nat.zero_le _)
  intro i hi lo
  induction n : r-i generalizing i with
  | zero =>
    have top : k<coord65 d (stop65 U i) := by
      rw [stop65,ite_eq_right (by omega)]
      cases d <;> exact hk
    obtain ⟨t,w⟩ := uniqueChunk65 (lane65 d L R) _ _ k lo top
    exact ⟨i,pick65 d t,hi,Or.inr ⟨hi,t,rfl,(w t).mpr rfl⟩⟩
  | succ n ih =>
    have t : i<r := by omega
    by_cases g : k<coord65 d (U.src i)
    · rw [←show stop65 U i=U.src i by simp [stop65,t]] at g
      obtain ⟨a,w⟩ := uniqueChunk65 (lane65 d L R) _ _ k lo g
      exact ⟨i,pick65 d a,hi,Or.inr ⟨hi,a,rfl,(w a).mpr rfl⟩⟩
    by_cases z : k<coord65 d (U.dest (i+1))
    · exact ⟨i,6,hi,Or.inl ⟨rfl,t,by omega,z⟩⟩
    exact ih (i+1) t (by omega) (by omega)

def splitPiece65 (j : Nat) : Job :=
  ⟨seg L (U.src j).1 (U.dest (j+1)).1,seg R (U.src j).2 (U.dest (j+1)).2⟩

theorem regionSplit65 {j v : Nat} :
    region65 U d j 6 v ↔ j<r ∧ v∈block (side65 d (splitPiece65 U j)) := by
  have eq : side65 d (splitPiece65 U j)=
      seg (lane65 d L R) (coord65 d (U.src j)) (coord65 d (U.dest (j+1))) := by cases d <;> rfl
  rw [eq]
  constructor
  · rintro ⟨k,_,p,⟨_,t,l,h⟩|⟨_,s,ne,_⟩⟩
    · exact ⟨t,(rankSeg65 (laneStep65 U d t).2).mpr ⟨k,l,h,p⟩⟩
    have := congrArg Fin.val ne
    simp only [pick65,Fin.val_castSucc] at this
    have : (gapId65 d s).val=6 := this.symm
    omega
  rintro ⟨t,m⟩
  have g := (laneStep65 U d t).2
  obtain ⟨k,l,h,p⟩ := (rankSeg65 g).mp m
  exact ⟨k,Nat.lt_of_lt_of_le h g.2.1,p,Or.inl ⟨rfl,t,l,h⟩⟩

theorem pickInj65 {x y : Bool} {t s : Fin 3} (u : pick65 x t=pick65 y s) : x=y ∧ t=s := by
  have := congrArg Fin.val u
  cases x <;> cases y <;> simp [pick65,gapId65] at this ⊢ <;> omega

theorem regionGap65 (e : Nat) {j v : Nat} (hj : j≤r) (x : Bool) (t : Fin 3) :
    region65 U d j (pick65 x t) v ↔ d=x ∧
    ((U.item e j).gap (gapId65 x t)).low≤v ∧ v<((U.item e j).gap (gapId65 x t)).high := by
  rw [gapSide65]
  constructor
  · rintro ⟨k,_,eq,⟨ne,_⟩|⟨_,s,pc,l,u⟩⟩
    · have v6 : (gapId65 x t).val=6 := congrArg Fin.val ne
      omega
    obtain ⟨rfl,rfl⟩ := pickInj65 pc
    have z := (chunkRank65 (lane65 x L R) (laneBound65 U x hj).2).mpr ⟨k,l,u,eq⟩
    exact ⟨rfl,by omega,z.2⟩
  rintro ⟨rfl,lo,hi⟩
  have bd := (laneBound65 U d hj).2
  obtain ⟨k,l,u,eq⟩ := (chunkRank65 (lane65 d L R) (a:=coord65 d (U.dest j))
    (t:=t.val) (v:=v+1) bd).mp ⟨by omega,hi⟩
  exact ⟨k,Nat.lt_of_lt_of_le (chunkInside65 l u).2 bd,eq,Or.inr ⟨hj,t,rfl,l,u⟩⟩

#print axioms regionGap65
#print axioms regionSplit65
#print axioms slotFull65
end Cooling65.Packing
