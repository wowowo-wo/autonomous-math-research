import Slot65
namespace Cooling65.Packing

variable {S : Spider} {h : Nat} {b : Book S h} {J : Plan}
def laneH65 (F : Frame b) (d : Bool) := if d then F.R else F.L

theorem laneEq65 (F : Frame b) (d : Bool) :
    (laneH65 F d).track=lane65 d F.L.track F.R.track := by cases d <;> rfl

theorem unmarkedBlock65 (p : Legal b.problem J) {a : Nat} (m : a∈others65 b)
    (d : Bool) (pos : 0<(side65 d (J a)).w) :
    let T := lane65 d (chosenFrame p).L.track (chosenFrame p).R.track
    ∃ i j, Block T i j ∧ seg T i j=side65 d (J a) := by
  obtain ⟨ma,x,y⟩ := (otherMem65 b a).mp m
  obtain ⟨v,w⟩ := selectedApart p ma x y
  let F := chosenFrame p
  dsimp only
  cases d
  · exact (F.L.block_iff _ pos).mpr
      ⟨F.leftSpec.1.symm ▸ (p.bound _ ma).1,(F.leftSpec.2.2 _).mpr ⟨v.1,w.1⟩⟩
  exact (F.R.block_iff _ pos).mpr
    ⟨F.rightSpec.1.symm ▸ (p.bound _ ma).2,(F.rightSpec.2.2 _).mpr ⟨v.2,w.2⟩⟩

variable {L R : Track} {C : Cuts b.problem J} {U : Route65 L R C.r}

theorem followLane65 (f : Follows65 C U) (d : Bool) {i : Nat} (hi : i<C.r) :
    seg (lane65 d L R) (coord65 d (U.src i)) (coord65 d (U.dest (i+1))) =
    side65 d (J (C.b i)) := by
  cases d
  · exact (f i hi).2.2.1
  exact (f i hi).2.2.2

theorem groupWindow65 (p : Legal b.problem J) (f : Follows65 C U)
    {a : Nat} (m : a∈b.problem.ids) (single : ¬Split (J a)) (d : Bool)
    {i j : Nat} (g : Block (lane65 d L R) i j) (eq : seg (lane65 d L R) i j=side65 d (J a)) :
    coord65 d (U.dest (groupAt C a C.r))≤i ∧ j≤coord65 d (stop65 U (groupAt C a C.r)) := by
  have used : 0<(J a).l.w+(J a).r.w := by
    have v := congrArg Seg.w eq
    have := g.1
    cases d <;> simp only [seg,side65,Bool.false_eq_true,ite_false,ite_true] at v <;> omega
  constructor
  · cases hq : groupAt C a C.r with
    | zero => rw [U.first];cases d <;> exact Nat.zero_le _
    | succ z =>
      have := (cutIndex C a C.r (Nat.le_refl _)).1
      have hz : z<C.r := by omega
      have after := ((cutIndex C a C.r (Nat.le_refl _)).2 z hz).mp (by omega)
      apply blockOrder (laneStep65 U d hz).2 g
      rw [followLane65 f d hz,eq]
      have sp := (C.atCut z hz).2.2
      have w : 0<(side65 d (J a)).w := by
        rw [←eq];exact Nat.sub_pos_of_lt g.1
      unfold behind After at after
      cases d
      · exact Or.inr (after.1.resolve_left (Nat.ne_of_gt w))
      exact Or.inr (after.2.resolve_left (Nat.ne_of_gt w))
  unfold stop65
  split
  · next lt =>
    have before := (singleBefore65 C p m single used lt).mp (Nat.le_refl _)
    apply blockOrder g (laneStep65 U d lt).2
    rw [eq,followLane65 f d lt]
    cases d
    · exact before.1
    exact before.2
  cases d <;> exact g.2.1

#print axioms groupWindow65
end Cooling65.Packing
