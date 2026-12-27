import R006Lift
namespace Four
variable {r h g : Nat} {i j k u v : I} {s t : SetV}

theorem tokenLow (p : 0 < h) (ne : j ≠ k) {x} (a : token r k h j x) :
    Low r (k,h) x := by
  obtain ⟨i,z⟩ := x
  simp only [token] at a
  rcases a with ⟨rfl,b,c,d⟩|⟨rfl,w,rfl,f⟩
  · exact far ne p b (by omega) d
  · have no := disj _ _ ((swap _ _).trans w) i f
    simp [Low,valid,d,Nat.ne_of_gt p,no]

theorem movePost (p : 0 < h) (q : 0 < g) (b : h ≤ r)
    (u : h ≤ g+1) (a : Post r k h s) (L : Lift r (k,h) (k,g) s t) :
    Post r k g t := by
  intro j ne
  obtain ⟨⟨i,z⟩,zs,v⟩ := a j ne
  simp only [token] at v
  rcases v with ⟨rfl,c,d',e⟩|⟨rfl,w,rfl,f⟩
  · refine ⟨(i,min (z+1) (r+1)),L _ zs _ (along (by omega) (by omega))
      (far ne p (by omega) (by omega) (by omega)) (far ne q (by omega) (by omega) (by omega)),
      Or.inl ⟨rfl,?_,?_,?_⟩⟩ <;> dsimp <;> omega
  · refine ⟨(j,1),L _ zs _ (rev (first f)) (far ne p (by omega) (by omega) (by omega))
      (far ne q (by omega) (by omega) (by omega)),Or.inl ⟨rfl,?_,?_,?_⟩⟩ <;> dsimp <;> omega

theorem leavePost (hr : 0 < r) (a : Post r k 1 s) (b : join u k)
    (L : Lift r (k,1) (u,0) s t) : Core r u t := by
  refine ⟨k,?_⟩
  intro j ne
  obtain ⟨⟨i,z⟩,zs,v⟩ := a _ ne
  have to (d : Nat) (hd : step (j,d) (i,z)) (lo : r ≤ d) (hi : d ≤ r+1)
      (gg : d = r → gap k j = 1) :
      ∃ x, t (j,x) ∧ r ≤ x ∧ x ≤ r+2 ∧ (x = r → ¬ join u j) ∧ (x = r+2 → join u j) := by
    have no (e : d = r) := disj _ _ (gg e) u b
    refine ⟨d,L _ zs _ hd (far ne (by omega) (by omega) (by omega) (by omega)) ?_,
      lo,by omega,no,by omega⟩
    simp only [Low,valid,Four.d,ite_true,show d ≠ 0 by omega,ite_false]
    by_cases jn : join u j
    · have : d ≠ r := fun e => no e jn
      simp only [jn,ite_true]; omega
    simp only [jn,ite_false]; omega
  have := small k j
  simp only [token] at v
  rcases v with ⟨rfl,c,d',e⟩|⟨w,m,rfl,f⟩
  · apply to (min (z+1) (r+1)) (along (by omega) (by omega)) <;> omega
  · exact to 1 (rev (first f)) (by omega) (by omega) (by omega)

theorem peakLow (p : r < h) (ne : j ≠ k) {x} (a : peak r k j x) :
    Low r (k,h) x := by
  obtain ⟨i,z⟩ := x
  by_cases e : z = 0
  · subst z
    simp only [Low,valid,d,ite_true,Nat.ne_of_gt (show 0 < h by omega),ite_false];omega
  simp only [peak,token,Prod.mk.injEq,e, and_false,false_and,or_false,exists_false,false_or] at a
  rcases a with ⟨rfl,_,w,_⟩|⟨i,neq,⟨eq,ez⟩,_⟩
  · exact far ne (by omega) (by omega) (by omega) (by omega)
  · subst i
    exact far neq (by omega) (by omega) (by omega) (by omega)

theorem highHigh (p : r < h) (q : r < g) (a : High r k s)
    (L : Lift r (k,h) (k,g) s t) : High r k t := by
  intro j ne
  obtain ⟨x,xs,tk⟩ := a _ ne
  exact ⟨x,keep L xs (peakLow p ne tk) (peakLow q ne tk),tk⟩

theorem highPost (p : r < h) (hr : 0 < r) (a : High r k s)
    (L : Lift r (k,h) (k,r) s t) : Post r k r t := by
  intro j ne
  obtain ⟨x,xs,tk⟩ := a _ ne
  suffices ∃ y, step y x ∧ token r k r j y by
    obtain ⟨y,d,v⟩ := this
    exact ⟨y,L _ xs _ d (peakLow p ne (Or.inl v)) (tokenLow hr ne v),v⟩
  rcases tk with v|⟨u,rfl,f,_⟩|⟨i,_,rfl,w,u,f,z⟩
  · exact ⟨x,stay _,v⟩
  · exact ⟨(j,1),rev (first f),Or.inl ⟨rfl,by simp,by simp,by dsimp;omega⟩⟩
  · exact ⟨(u,0),first z,Or.inr ⟨rfl,w,rfl,f⟩⟩

theorem goodStep (hr : 0 < r) {p q} (e : step p q) (a : Good r p s) (L : Lift r p q s t) :
    Good r q t := by
  obtain ⟨i,h⟩ := p
  obtain ⟨j,g⟩ := q
  simp only [Good] at *
  by_cases b : h = 0
  · subst h
    simp only [ite_true] at a
    by_cases c : g=0
    · subst g; exact core_core a L
    obtain ⟨rfl,w⟩ := edge_core (by omega : 0 < g) e
    simpa only [Nat.one_ne_zero,ite_false,show 1 ≤ r by omega,ite_true] using
      (Or.inl (enter hr a w L) : Pre r j 1 t ∨ Post r j 1 t)
  by_cases c : g = 0
  · subst g
    obtain ⟨rfl,w⟩ := edge_core (by omega : 0 < h) (rev e)
    simp only [Nat.one_ne_zero,ite_false,show 1 ≤ r by omega,ite_true] at a
    exact a.elim (fun z => leavePre hr z w L) (fun z => leavePost hr z w L)
  obtain ⟨rfl,u,v⟩ := edge_pos (by omega : 0<h) (by omega : 0<g) e
  simp only [b,c,ite_false] at a ⊢
  split at a <;> split
  · exact a.elim (fun z => Or.inl (movePre (by omega) (by omega) (by omega) (by omega) u v z L))
      (fun z => Or.inr (movePost (by omega) (by omega) (by omega) u z L))
  · have ew : h = r := by omega
    have eg : g = r+1 := by omega
    subst h; subst g
    rcases a with z|z
    · exact peakPre hr z L
    · intro i ne
      obtain ⟨x,xs,tok⟩ := z _ ne
      exact ⟨x,keep L xs (tokenLow hr ne tok) (peakLow (by omega) ne (Or.inl tok)),Or.inl tok⟩
  · have eg : g = r := by omega
    subst g
    exact Or.inr (highPost (by omega) hr a L)
  · exact highHigh (by omega) (by omega) a L
end Four
