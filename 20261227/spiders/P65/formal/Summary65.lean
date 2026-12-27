import Ranks
namespace Cooling65.Packing
variable {h c e a i : Nat} {g : Nat → Nat}

theorem positions (s : TimeSplit h c e g) (pos : 0<a) (u : i ∈ assigned (h+2) g a) :
    (i<c+1-e ∧ 0<width (leftCol c e g) a ∧ c+1-e≤i+last (leftCol c e g) a) ∨
    (c<i ∧ i<h ∧ 0<width (rightCol h c g) a ∧ i≤c+last (rightCol h c g) a) ∨
    (h≤i ∧ 0<copies (g h) (g (h+1)) a) := by
  obtain ⟨iq,ga⟩ := (mem _ _ _ _).mp u
  obtain ⟨bit,cut,size,mark⟩ := s
  by_cases l : i<c+1-e
  · have eq : (leftCol c e g).g (c+1-e-1-i) = a := by
      change g (c+1-e-1-(c+1-e-1-i))=a
      rw [show c+1-e-1-(c+1-e-1-i)=i by omega,ga]
    obtain ⟨w,t⟩ := atRank (j:=c+1-e-1-i) (by simp [leftCol];omega) eq
    exact .inl ⟨l,w,by omega⟩
  by_cases r : i<h
  · have gt : c<i := by
      by_cases v : c<i
      · exact v
      have := mark (by omega) (by omega)
      rw [show c=i by omega,ga] at this;omega
    have eq : (rightCol h c g).g (i-(c+1)) = a := by
      change g (c+1+(i-(c+1)))=a
      rw [show c+1+(i-(c+1))=i by omega,ga]
    obtain ⟨w,t⟩ := atRank (j:=i-(c+1)) (by simp [rightCol];omega) eq
    exact .inr (.inl ⟨gt,r,w,by omega⟩)
  refine .inr (.inr ⟨by omega,?_⟩)
  unfold copies
  have z : i=h ∨ i=h+1 := by omega
  rcases z with rfl|rfl <;> simp [ga] <;> omega

theorem firstRank (s : TimeSplit h c e g) (w : 0<width (leftCol c e g) a) :
    LeftTime c e (last (leftCol c e g) a) ∈ assigned (h+2) g a := by
  have bound : last (leftCol c e g) a ≤ c+1-e := lastBound _ _
  have k := noLater (leftCol c e g) a
  have n := s.size
  have p := peak _ _ w
  apply (mem _ _ _ _).mpr
  constructor
  · unfold LeftTime;omega
  change g (c+1-e-1-(last (leftCol c e g) a-1))=a at p
  rw [show LeftTime c e (last (leftCol c e g) a) =
    c+1-e-1-(last (leftCol c e g) a-1) by unfold LeftTime;omega]
  exact p

theorem finalRank (w : 0<width (rightCol h c g) a) :
    RightTime c (last (rightCol h c g) a) ∈ assigned (h+2) g a := by
  have bound : last (rightCol h c g) a ≤ h-(c+1) := lastBound _ _
  have k := noLater (rightCol h c g) a
  have p := peak _ _ w
  apply (mem _ _ _ _).mpr
  constructor
  · unfold RightTime;omega
  change g (c+1+(last (rightCol h c g) a-1))=a at p
  rw [show RightTime c (last (rightCol h c g) a) =
    c+1+(last (rightCol h c g) a-1) by unfold RightTime;omega]
  exact p

theorem timeSummary (s : TimeSplit h c e g) (pos : 0<a) :
    Summary c e h (copies (g h) (g (h+1)) a) (rawPair h c e g a)
      (assigned (h+2) g a) (stamp (h+2)) := by
  have cl : last (leftCol c e g) a ≤ c+1-e := lastBound _ _
  have cr : last (rightCol h c g) a ≤ h-(c+1) := lastBound _ _
  have bit := s.bit
  have cut := s.cut
  have bound := s.size
  refine ⟨bit,cut,?_,splitCount s pos,?_,?_,?_,?_,?_⟩
  · change (raw (leftCol c e g) a).stop+e≤c+1
    rw [rawStop];omega
  · intro nz w
    change 0<width (leftCol c e g) a at w
    change _=LeftTime c e (raw (leftCol c e g) a).stop
    rw [rawStop]
    have p := positions s pos (List.min_mem nz)
    have q := List.min_le_of_mem (firstRank s w)
    unfold LeftTime at q
    unfold stamp LeftTime;omega
  · intro nz k w
    change 0<width (rightCol h c g) a at w
    change _=RightTime c (raw (rightCol h c g) a).stop
    rw [rawStop]
    have p := positions s pos (List.max_mem nz)
    have q := List.le_max_of_mem (finalRank w)
    unfold RightTime at q
    unfold stamp RightTime;omega
  · intro nz k
    have endpt : g h=a ∨ g (h+1)=a := by unfold copies at k;split at k <;> split at k <;> omega
    rcases endpt with v|v
    · have q := List.le_max_of_mem ((mem (h+2) g a h).mpr ⟨by omega,v⟩)
      unfold stamp;omega
    · have q := List.le_max_of_mem ((mem (h+2) g a (h+1)).mpr ⟨by omega,v⟩)
      unfold stamp;omega
  · intro nz w k
    change width (rightCol h c g) a=0 at w
    have := positions s pos (List.max_mem nz)
    unfold stamp;omega
  · intro nz w
    change width (leftCol c e g) a=0 at w
    have := positions s pos (List.min_mem nz)
    unfold stamp;omega

theorem exactCharge (s : TimeSplit h c e g) (pos : 0<a) :
    Required (axis c e) (stamp (h+2)) (assigned (h+2) g a) =
      charge c e h (copies (g h) (g (h+1)) a) (rawPair h c e g a) := by
  apply numerical (timeSummary s pos) (mono _)
  intro nz empty bit
  change width (leftCol c e g) a=0 at empty
  have := positions s pos (List.min_mem nz)
  have := s.size
  unfold stamp;omega
#print axioms exactCharge
end Cooling65.Packing
