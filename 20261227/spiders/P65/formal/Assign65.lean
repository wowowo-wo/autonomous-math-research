import Window65
namespace Cooling65.Packing

variable {S : Spider} {h : Nat} {b : Book S h} {J : Plan}
variable {C : Cuts b.problem J} {L R : Track} (U : Route65 L R C.r)

def Represents65 (a : Nat) (q : Fin 7) :=
  ∀ (d : Bool) (v : Nat), v∈block (side65 d (J a)) →
    ∃ k, k<(lane65 d L R).n ∧ (lane65 d L R).rank k=v+1 ∧
      Slot65 U d (groupAt C a C.r) k q

theorem atSplit65 (f : Follows65 C U) {i : Nat} (hi : i<C.r) :
    Represents65 (C:=C) U (C.b i) 6 := by
  intro d v w
  rw [←followLane65 f d hi] at w
  have p := (laneStep65 U d hi).2
  obtain ⟨k,x,y,z⟩ := (rankSeg65 p).mp w
  rw [groupOfCut65 C hi]
  exact ⟨k,Nat.lt_of_lt_of_le y p.2.1,z,Or.inl ⟨rfl,hi,x,y⟩⟩

def CompleteCuts65 (C : Cuts b.problem J) :=
  ∀ a, (∃ i, i<C.r ∧ C.b i=a) ↔ a∈b.problem.ids ∧ boundaryArm b J a

variable (p : Legal b.problem J)
variable (V : Route65 (chosenFrame p).L.track (chosenFrame p).R.track C.r)

theorem sideTask65 (f : Follows65 C V) {a : Nat} (m : a∈others65 b)
    (single : ¬Split (J a)) (d : Bool) (pos : 0<(side65 d (J a)).w) :
    ∃ q, Represents65 (C:=C) V a q := by
  obtain ⟨i,j,g,eq⟩ := unmarkedBlock65 p m d pos
  obtain ⟨l,r⟩ := groupWindow65 p f ((otherMem65 b a).mp m).1 single d g eq
  have clean : Clean65 (laneH65 (chosenFrame p) d) := by
    cases d
    · exact (chosenFrame p).clean65.1
    exact (chosenFrame p).clean65.2
  rw [←laneEq65] at g
  obtain ⟨t,x,y⟩ := oneChunk65 clean g l r
  rw [laneEq65] at g x y
  refine ⟨pick65 d t,?_⟩
  intro d' v w
  have hq : d'=d := by
    have := blockMem.mp w
    unfold Split at single
    cases d <;> cases d' <;> first | rfl | (simp [side65,Seg.stop] at pos this;omega)
  subst d'
  rw [←eq] at w
  obtain ⟨k,u,z,e⟩ := (rankSeg65 g).mp w
  exact ⟨k,Nat.lt_of_lt_of_le z g.2.1,e,Or.inr ⟨(cutIndex C a C.r (Nat.le_refl _)).1,
    t,rfl,Nat.le_trans x u,Nat.lt_of_lt_of_le z y⟩⟩

theorem assignTasks65 (f : Follows65 C V) (all : CompleteCuts65 C) :
    ∃ task : Nat → Fin 7,
      (∀ a∈others65 b, Represents65 (C:=C) V a (task a)) ∧
      ∀ i, i<C.r → task (C.b i)=6 := by
  classical
  have choose (a : Nat) : ∃ q : Fin 7, (a∈others65 b → Represents65 (C:=C) V a q) ∧
      (Split (J a) → q=6) := by
    by_cases m : a∈others65 b
    · by_cases sp : Split (J a)
      · obtain ⟨ma,x,y⟩ := (otherMem65 b a).mp m
        obtain ⟨i,hi,rfl⟩ := (all a).mpr ⟨ma,x,y,sp⟩
        exact ⟨6,fun _ => atSplit65 V f hi,fun _ => rfl⟩
      have ex : ∃ q, Represents65 (C:=C) V a q := by
        by_cases l : 0<(J a).l.w
        · exact sideTask65 p V f m sp false l
        by_cases r : 0<(J a).r.w
        · exact sideTask65 p V f m sp true r
        refine ⟨6,?_⟩
        intro d v w
        have := blockMem.mp w
        cases d <;> simp [side65,Seg.stop] at this <;> omega
      obtain ⟨q,hq⟩ := ex
      exact ⟨q,fun _ => hq,fun t => False.elim (sp t)⟩
    exact ⟨6,fun t => False.elim (m t),fun _ => rfl⟩
  exact ⟨fun a => Classical.choose (choose a),fun a => (Classical.choose_spec (choose a)).1,
    fun i u => (Classical.choose_spec (choose _)).2 (C.atCut i u).2.2⟩

#print axioms assignTasks65
end Cooling65.Packing
