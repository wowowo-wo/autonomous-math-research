import Tag65
namespace Cooling65.Packing

theorem sidePrice65 (e : Nat) (A : Job) (d : Bool) {v : Nat} (p : v∈block (side65 d A)) :
    A.l.w+A.r.w≠0 ∧ (side65 d A).x+2*(side65 d A).w-1+e ≤ price e A := by
  have := blockMem.mp p
  cases d <;> simp [side65,Seg.stop] at this ⊢ <;> unfold price <;> (repeat' split) <;> omega

variable {S : Spider} {h : Nat} {b : Book S h} {J : Plan}
variable (p : Legal b.problem J) {C : Cuts b.problem J}
  (V : Route65 (chosenFrame p).L.track (chosenFrame p).R.track C.r)
  {task : Nat → Fin 7} {ids : List Nat}

theorem fillGaps65 (rep : ∀ a∈others65 b, Represents65 (C:=C) V a (task a))
    (perm : ids.Perm (others65 b))
    (asc : (ids.map (tag65 C task)).Pairwise (fun a b => a.length≤b.length))
    {j : Nat} (hj : j≤C.r) (i : Fin 6)
    (le : ((V.item b.e j).gap i).low≤((V.item b.e j).gap i).high) :
    Steps b.e ((V.item b.e j).gap i).low
      (select (ids.map (tag65 C task)) j i.val) ((V.item b.e j).gap i).high := by
  obtain ⟨d,t,rfl⟩ := gapSurj65 i
  apply subSteps65 _ _ _ _ _ (fun a => side65 d (J a)) _ asc le
  intro v lo hi
  obtain ⟨a,m,z,u,w⟩ := gapCover65 p V rep hj d t lo hi
  obtain ⟨ma,x,y⟩ := (otherMem65 b a).mp m
  obtain ⟨nz,c⟩ := sidePrice65 b.e (J a) d w
  have fit := p.fit a ma
  rw [ordinary b x y] at fit
  refine ⟨a,perm.mem_iff.mpr m,?_,?_,w,Nat.le_trans c fit⟩
  · simp only [tag65,ite_eq_right nz,z]
  simp only [tag65,u,pick65,Fin.val_castSucc]

theorem fillSplit65 (f : Follows65 C V) (all : CompleteCuts65 C)
    (split : ∀ i, i<C.r → task (C.b i)=6) (perm : ids.Perm (others65 b)) (j : Nat) :
    (V.item b.e j).need=0 ∨ ∃ n∈select (ids.map (tag65 C task)) j 6, (V.item b.e j).need≤n := by
  by_cases t : j<C.r
  · have tr := f j t
    obtain ⟨m,x,y,sp⟩ := (all _).mp ⟨j,t,rfl⟩
    have nz : (J (C.b j)).l.w+(J (C.b j)).r.w≠0 := by omega
    have fit := p.fit _ m
    rw [ordinary b x y] at fit
    refine Or.inr ⟨S.len (C.b j),?_,?_⟩
    · have mem := perm.mem_iff.mpr ((otherMem65 b _).mpr ⟨m,x,y⟩)
      apply List.mem_map.mpr
      refine ⟨tag65 C task (C.b j),List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,mem,rfl⟩,?_⟩,rfl⟩
      exact decide_eq_true ⟨by simp only [tag65,ite_eq_right nz,groupOfCut65 C t],
        by simp only [tag65,split j t];rfl⟩
    simp only [Route65.item,ite_eq_left t,splitJob,tr.2.2.1,tr.2.2.2]
    exact fit
  exact Or.inl (by simp [Route65.item,t,tailJob])

theorem sweepComplete65 (big : 1≤h) (yes : run S (h+2)=true) : sweep65 S h=true := by
  obtain ⟨b,J,best⟩ := (optimal_iff big).mp yes
  obtain ⟨C,bd,all,V,f,tr⟩ := traceOfBest65 best
  obtain ⟨task,rep,sp⟩ := assignTasks65 best.1 V f all
  obtain ⟨ids,perm,lens⟩ := sortedIds65 b
  have input : (ids.map (tag65 C task)).map Ticket.length=lengths65 b := by
    rw [List.map_map];exact lens
  have asc : (lengths65 b).Pairwise (· ≤ ·) := sortedOrder _
  have seq : (ids.map (tag65 C task)).Pairwise (fun a b => a.length≤b.length) :=
    List.pairwise_map.mp (input.symm ▸ asc : ((ids.map (tag65 C task)).map Ticket.length).Pairwise (· ≤ ·))
  have fit : Fits b.e (C.r+1) (V.item b.e) (ids.map (tag65 C task)) := by
    intro j hj
    exact ⟨fillSplit65 best.1 V f all sp perm j,
      fun i => fillGaps65 best.1 V rep perm seq (by omega) i (traceRegular tr j (Nat.zero_le _) hj i)⟩
  apply sweep_iff65.mpr
  refine ⟨b,chosenFrame best.1,C.r,bd,(checkFrame_iff65 _ bd).mp ?_⟩
  exact certifiedPlan (fuelBound65 b bd) (grading C best) best (tagLabel65 best perm)
    asc (V.item b.e) tr input fit

#print axioms sweepComplete65
end Cooling65.Packing
