import Frames
namespace Cooling65.Packing

variable {S : Spider} {h : Nat} {b : Book S h} {J : Plan}

def chosenFrame (p : Legal b.problem J) : Frame b :=
  ⟨_,_,pickFrame p⟩

theorem Frame.leftSpec (F : Frame b) :
    F.L.n=b.problem.left ∧ F.L.track.n+F.a.l.w+F.d.l.w=b.problem.left ∧
    ∀ s, (Apart s F.L.a ∧ Apart s F.L.b ↔ Apart s F.a.l ∧ Apart s F.d.l) :=
  carve_spec _ _ _ F.ok.1.1.1 F.ok.2.1.1.1 F.ok.2.2.1

theorem Frame.rightSpec (F : Frame b) :
    F.R.n=b.problem.right ∧ F.R.track.n+F.a.r.w+F.d.r.w=b.problem.right ∧
    ∀ s, (Apart s F.R.a ∧ Apart s F.R.b ↔ Apart s F.a.r ∧ Apart s F.d.r) :=
  carve_spec _ _ _ F.ok.1.1.2 F.ok.2.1.1.2 F.ok.2.2.2

theorem selectedApart (p : Legal b.problem J) {a : Nat} (m : a∈b.problem.ids)
    (x : b.x≠a) (y : b.y≠a) :
    Independent (J a) (chosenFrame p).a ∧ Independent (J a) (chosenFrame p).d := by
  have single (i : Nat) (hi : i≤S.arms) (ne : i≠a) :
      Independent (J a) (selected65 J i) := by
    by_cases z : i=0
    · simp [selected65,z,blank65,Independent,Apart]
    rw [selected65,ite_eq_right z]
    exact p.apart a m i ((bookId b i).mpr ⟨by omega,hi⟩) (Ne.symm ne)
  have := (bookId b a).mp m
  have := b.by'
  exact ⟨single _ b.bx x,single _ (by unfold secondId;split <;> omega)
    (by unfold secondId;split <;> omega)⟩

def TracksJob (L R : Track) (x y : Pos) (A : Job) :=
  Block L x.1 y.1 ∧ Block R x.2 y.2 ∧
  seg L x.1 y.1=A.l ∧ seg R x.2 y.2=A.r

theorem splitBlocks (p : Legal b.problem J) {a : Nat} (m : a∈b.problem.ids)
    (u : boundaryArm b J a) :
    ∃ x y, TracksJob (chosenFrame p).L.track (chosenFrame p).R.track x y (J a) := by
  let F := chosenFrame p
  obtain ⟨ex,ey,sl,sr⟩ := u
  obtain ⟨v,w⟩ := selectedApart p m ex ey
  obtain ⟨i,j,bl,el⟩ := (F.L.block_iff _ sl).mpr
    ⟨F.leftSpec.1.symm ▸ (p.bound _ m).1,(F.leftSpec.2.2 _).mpr ⟨v.1,w.1⟩⟩
  obtain ⟨k,t,br,er⟩ := (F.R.block_iff _ sr).mpr
    ⟨F.rightSpec.1.symm ▸ (p.bound _ m).2,(F.rightSpec.2.2 _).mpr ⟨v.2,w.2⟩⟩
  exact ⟨(i,k),(j,t),bl,br,el,er⟩

theorem blockOrder {T : Track} {i j k t : Nat} (a : Block T i j) (d : Block T k t)
    (u : (seg T i j).w=0 ∨ (seg T i j).stop ≤ (seg T k t).x) : j≤k := by
  unfold Block at a d
  have := T.positive i (by omega)
  have := T.positive k (by omega)
  unfold Seg.stop seg at u
  simp only at u
  by_cases e : j≤k
  · exact e
  have := rankDelta T (show k≤j-1 by omega) (by omega)
  omega

theorem blockChain {L R : Track} {x y z w : Pos} {A B : Job}
    (u : TracksJob L R x y A) (v : TracksJob L R z w B) (o : Before A B) :
    y.1≤z.1 ∧ y.2≤z.2 := by
  unfold Before at o
  rw [←u.2.2.1,←u.2.2.2,←v.2.2.1,←v.2.2.2] at o
  exact ⟨blockOrder u.1 v.1 o.1,blockOrder u.2.1 v.2.1 o.2⟩

#print axioms splitBlocks
#print axioms blockChain
end Cooling65.Packing
