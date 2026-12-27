import Cap65
namespace Cooling65.Packing

structure Route65 (L R : Track) (r : Nat) where
  src : Nat → Pos
  dest : Nat → Pos
  first : dest 0=(0,0)
  step : ∀ i, i<r → ValidChoice L R (dest i) (src i) (dest (i+1))

variable {L R : Track} {r : Nat}

def Route65.item (U : Route65 L R r) (e i : Nat) :=
  if i<r then splitJob L R e (U.dest i) (U.src i) (U.dest (i+1))
  else tailJob L R (U.dest i)

theorem Route65.bound (U : Route65 L R r) {i : Nat} (u : i≤r) :
    (U.dest i).1≤L.n ∧ (U.dest i).2≤R.n := by
  cases i with
  | zero => simp [U.first]
  | succ i =>
    have t := U.step i u
    exact ⟨t.2.2.1.2.1,t.2.2.2.2.1⟩

variable {S : Spider} {h : Nat} {b : Book S h} {J : Plan}

theorem makeTrace65 (F : Frame b) (U : Route65 F.L.track F.R.track r)
    (small : ∀ i, i<r → (U.item b.e i).need ≤ cap65 S h) :
    Trace (factory F.L.track F.R.track b.e (cap65 S h)) (U.item b.e) (r+1) 0 (0,0) := by
  suffices z : ∀ k, k≤r →
      Trace (factory F.L.track F.R.track b.e (cap65 S h)) (U.item b.e) (r+1) k (U.dest k) by
    simpa [U.first] using z 0 (Nat.zero_le _)
  intro k hk
  induction d : r-k generalizing k with
  | zero =>
    have eq : k=r := by omega
    subst k
    have bd := U.bound (Nat.le_refl _)
    apply Trace.load (q:=lastPos F.L.track F.R.track) (by omega)
    · simpa [Route65.item] using F.finish bd.1 bd.2
    exact Trace.finish (by simp [factory])
  | succ d ih =>
    have lt : k<r := by omega
    have cost := small k lt
    simp only [Route65.item,ite_eq_left lt,splitJob] at cost
    apply Trace.load (q:=U.dest (k+1)) (by omega)
    · rw [Route65.item,ite_eq_left lt];exact F.pick (U.step k lt) cost
    exact ih (k+1) (by omega) (by omega)

def Follows65 (C : Cuts b.problem J) (U : Route65 L R C.r) :=
  ∀ i, i<C.r → TracksJob L R (U.src i) (U.dest (i+1)) (J (C.b i))

theorem routeOfCuts (p : Legal b.problem J) (C : Cuts b.problem J)
    (u : ∀ i, i<C.r → boundaryArm b J (C.b i)) :
    ∃ U : Route65 (chosenFrame p).L.track (chosenFrame p).R.track C.r, Follows65 C U := by
  classical
  let F := chosenFrame p
  have choose (i : Nat) : ∃ z : Pos × Pos, i<C.r →
      TracksJob F.L.track F.R.track z.1 z.2 (J (C.b i)) := by
    by_cases t : i<C.r
    · obtain ⟨x,y,g⟩ := splitBlocks p (C.atCut i t).1 (u i t)
      exact ⟨(x,y),fun _ => g⟩
    exact ⟨((0,0),(0,0)),fun e => False.elim (t e)⟩
  let src := fun i => (Classical.choose (choose i)).1
  let dest : Nat → Pos := fun n => match n with
    | 0 => (0,0)
    | i+1 => (Classical.choose (choose i)).2
  have atI (i : Nat) (t : i<C.r) :
      TracksJob F.L.track F.R.track (src i) (dest (i+1)) (J (C.b i)) :=
    Classical.choose_spec (choose i) t
  refine ⟨⟨src,dest,rfl,?_⟩,atI⟩
  intro i hi
  have v := atI i hi
  have ord : (dest i).1 ≤ (src i).1 ∧ (dest i).2 ≤ (src i).2 := by
    cases i with
    | zero => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
    | succ i => exact blockChain (atI i (by omega)) v (C.chain i _ (by omega) hi).2
  exact ⟨ord.1,ord.2,v.1,v.2.1⟩

theorem traceOfBest65 (best : Best b.problem J) :
    ∃ C : Cuts b.problem J, C.r≤S.arms ∧
    (∀ a, (∃ i, i<C.r ∧ C.b i=a) ↔ a∈b.problem.ids ∧ boundaryArm b J a) ∧
    ∃ U : Route65 (chosenFrame best.1).L.track (chosenFrame best.1).R.track C.r,
      Follows65 C U ∧ Trace (factory (chosenFrame best.1).L.track
        (chosenFrame best.1).R.track b.e (cap65 S h)) (U.item b.e) (C.r+1) 0 (0,0) := by
  obtain ⟨C,bd,all⟩ := fullCuts b best
  obtain ⟨U,ok⟩ := routeOfCuts best.1 C (fun i t => ((all _).mp ⟨i,t,rfl⟩).2)
  refine ⟨C,bd,all,U,ok,makeTrace65 (chosenFrame best.1) U ?_⟩
  intro i hi
  have v := ok i hi
  have m := (C.atCut i hi).1
  have fit := best.1.fit _ m
  rw [(C.atCut i hi).2.1] at fit
  simp only [Route65.item,ite_eq_left hi,splitJob,v.2.2.1,v.2.2.2]
  exact Nat.le_trans fit (armCap m)

#print axioms traceOfBest65
end Cooling65.Packing
