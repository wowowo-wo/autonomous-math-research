import Assign65
namespace Cooling65.Packing

variable {S : Spider} {h : Nat} {b : Book S h} {J : Plan}

theorem rankFree65 (F : Frame b) (d : Bool) {v k : Nat}
    (lt : k<(lane65 d F.L.track F.R.track).n)
    (eq : (lane65 d F.L.track F.R.track).rank k=v+1) :
    v<(laneH65 F d).n ∧ Apart ⟨v,1⟩ (side65 d F.a) ∧ Apart ⟨v,1⟩ (side65 d F.d) := by
  rw [←laneEq65] at lt eq
  have w := ((laneH65 F d).exactRanks v).mp ⟨k,lt,eq⟩
  have ap : Apart ⟨v,1⟩ (laneH65 F d).a ∧ Apart ⟨v,1⟩ (laneH65 F d).b := by
    unfold Holes.free Seg.stop at w
    unfold Apart Seg.stop
    simp only
    omega
  refine ⟨w.1,?_⟩
  cases d
  · exact (F.leftSpec.2.2 _).mp ap
  exact (F.rightSpec.2.2 _).mp ap

theorem laneFull65 (p : Legal b.problem J) (d : Bool) :
    Tiling b.problem.ids (fun a => side65 d (J a)) (laneH65 (chosenFrame p) d).n := by
  cases d
  · change Tiling _ _ (chosenFrame p).L.n
    rw [(chosenFrame p).leftSpec.1]
    exact ⟨b.problem.nd,fun i m => (p.bound i m).1,fun i m j n z => (p.apart i m j n z).1,p.left⟩
  change Tiling _ _ (chosenFrame p).R.n
  rw [(chosenFrame p).rightSpec.1]
  exact ⟨b.problem.nd,fun i m => (p.bound i m).2,fun i m j n z => (p.apart i m j n z).2,p.right⟩

theorem unmarkedCover65 (p : Legal b.problem J) (d : Bool) {v k : Nat}
    (lt : k<(lane65 d (chosenFrame p).L.track (chosenFrame p).R.track).n)
    (eq : (lane65 d (chosenFrame p).L.track (chosenFrame p).R.track).rank k=v+1) :
    ∃ a∈others65 b, v∈block (side65 d (J a)) := by
  obtain ⟨bd,x,y⟩ := rankFree65 (chosenFrame p) d lt eq
  obtain ⟨a,m,z⟩ := List.mem_flatMap.mp ((paved (laneFull65 p d)).mem_iff.mpr (List.mem_range.mpr bd))
  have ap (i : Nat) (u : Apart ⟨v,1⟩ (side65 d (selected65 J i))) : i≠a := by
    intro e
    subst i
    have pos := ((bookId b _).mp m).1
    rw [selected65,ite_eq_right (Nat.ne_of_gt pos)] at u
    exact noOverlap u (blockMem.mpr ⟨Nat.le_refl _,Nat.lt_succ_self _⟩) z
  have u := ap b.x x
  have t := ap (secondId b) y
  have ne : b.y≠a := by unfold secondId at t; split at t <;> omega
  exact ⟨a,(otherMem65 b a).mpr ⟨m,u,ne⟩,z⟩

variable {C : Cuts b.problem J} (p : Legal b.problem J)
  (V : Route65 (chosenFrame p).L.track (chosenFrame p).R.track C.r)
  {task : Nat → Fin 7}

theorem gapCover65 (rep : ∀ a∈others65 b, Represents65 (C:=C) V a (task a))
    {j : Nat} (hj : j≤C.r) (d : Bool) (t : Fin 3) {v : Nat}
    (lo : ((V.item b.e j).gap (gapId65 d t)).low≤v)
    (hi : v<((V.item b.e j).gap (gapId65 d t)).high) :
    ∃ a∈others65 b, groupAt C a C.r=j ∧ task a=pick65 d t ∧ v∈block (side65 d (J a)) := by
  rw [gapSide65] at lo hi
  have bound := (laneBound65 V d hj).2
  obtain ⟨k,l,u,eq⟩ := (chunkRank65 (lane65 d (chosenFrame p).L.track (chosenFrame p).R.track)
    (a:=coord65 d (V.dest j)) (t:=t.val) (v:=v+1) bound).mp ⟨by omega,hi⟩
  have lt := Nat.lt_of_lt_of_le (chunkInside65 l u).2 bound
  obtain ⟨a,m,z⟩ := unmarkedCover65 p d lt eq
  obtain ⟨k',lt',eq',s⟩ := rep a m d v z
  have same := indexUnique65 lt' lt (eq'.trans eq.symm)
  subst k'
  have both := slotUnique65 V d s (j:=groupAt C a C.r) (v:=j) (b:=pick65 d t)
    (Or.inr ⟨hj,t,rfl,l,u⟩)
  exact ⟨a,m,both.1,both.2,z⟩

#print axioms gapCover65
end Cooling65.Packing
