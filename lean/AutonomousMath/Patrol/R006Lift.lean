import R006Four
namespace Four
variable {r h g : Nat} {i j k u v : I} {s t : SetV}

theorem far (a : i ≠ k) (b : 0 < h) {z : Nat} (c : 0 < z) (d' : z ≤ 2*r+1)
    (e : r < h+z+gap k i) : Low r (k,h) (i,z) := by
  simp only [Low,valid,d, Nat.ne_of_gt b,Nat.ne_of_gt c,Ne.symm a,ite_false]
  exact ⟨d',e⟩

theorem above (b : 0 < h) {z : Nat} (c : 0 < z) (d' : z ≤ 2*r+1)
    (e : r < h+z+gap k i) (f : i=k → r+h < z) : Low r (k,h) (i,z) := by
  by_cases a : i=k
  · subst i; simp only [Low,valid,same]; specialize f rfl; omega
  exact far a b c d' e

theorem core_far {z : Nat} (b : r < z) (c : z ≤ 2*r+1) :
    Low r (u,0) (i,z) := by
  simp only [Low,valid,d,ite_true,show z ≠ 0 by omega,ite_false]
  split <;> omega

theorem core_core (a : Core r u s) (L : Lift r (u,0) (v,0) s t) : Core r v t := by
  obtain ⟨m,h⟩ := a
  refine ⟨m,?_⟩
  intro j hj
  obtain ⟨z,zs,l,b,_,_⟩ := h _ hj
  exact ⟨r+1,L _ zs _ (along (by omega) (by omega)) (core_far (by omega) (by omega))
    (core_far (by omega) (by omega)),by omega,by omega,by omega,by omega⟩

theorem enter (hr : 0 < r) (a : Core r u s) (b : join u k)
    (L : Lift r (u,0) (k,1) s t) : Pre r k 1 t := by
  obtain ⟨m,H⟩ := a
  refine ⟨m,?_,?_⟩
  · intro hj
    obtain ⟨z,zs,l,c,f,_⟩ := H _ hj
    have d : z ≠ r := fun e => f e b
    refine ⟨r+2, L _ zs _ (along (by omega) (by omega)) (core_far (by omega) (by omega))
      ?_,by omega,by omega⟩
    simp only [Low,valid,same]; omega
  intro j hj ne
  obtain ⟨z,zs,l,c,_,f⟩ := H _ hj
  have e : t (j,r+1) := L _ zs _ (along (by omega) (by omega))
    (core_far (by omega) (by omega)) (far ne (by omega) (by omega) (by omega) (by omega))
  refine ⟨e,?_⟩
  have := small k j
  by_cases a' : gap k j = 0
  · rwa [show r+2-1-gap k j = r+1 by omega]
  have no := disj k j (by omega) u b
  have e' : z ≠ r+2 := fun h => no (f h)
  rw [show r+2-1-gap k j = r by omega]
  apply L _ zs _ (along (by omega) (by omega)) _ (far ne (by omega) hr (by omega) (by omega))
  simp [Low,valid, d,Nat.ne_of_gt hr,no];omega

theorem leavePre (hr : 0 < r) (a : Pre r k 1 s) (b : join u k)
    (L : Lift r (k,1) (u,0) s t) : Core r u t := by
  obtain ⟨m,H,F⟩ := a
  refine ⟨m,?_⟩
  intro j hj
  by_cases ne : j = k
  · subst j
    obtain ⟨z,zs,l,c⟩ := H hj
    refine ⟨r+2,L _ zs _ (along (by omega) (by omega)) ?_ (core_far (by omega) (by omega)),
      by omega,by omega,by omega,fun _ => b⟩
    simp only [Low,valid,same];omega
  exact ⟨r+1, keep L (F _ hj ne).1 (far ne (by omega) (by omega) (by omega) (by omega))
    (core_far (by omega) (by omega)),by omega,by omega,by omega,by omega⟩

theorem movePre (p : 0 < h) (q : 0 < g) (b : h ≤ r) (c : g ≤ r)
    (u : h ≤ g+1) (v : g ≤ h+1) (a : Pre r k h s) (L : Lift r (k,h) (k,g) s t) :
    Pre r k g t := by
  obtain ⟨m,H,F⟩ := a
  refine ⟨m,?_,?_⟩
  · intro hj
    obtain ⟨z,zs,l,d⟩ := H hj
    refine ⟨r+max h g+1,L _ zs _ (along (by omega) (by omega)) ?_ ?_,by omega,by omega⟩ <;>
      simp only [Low,valid,same] <;> omega
  intro j hj ne
  obtain ⟨x,y⟩ := F _ hj ne
  have := small k j
  refine ⟨keep L x (far ne p (by omega) (by omega) (by omega)) (far ne q (by omega) (by omega) (by omega)),?_⟩
  exact L _ y _ (along (by omega) (by omega)) (far ne p (by omega) (by omega) (by omega))
    (far ne q (by omega) (by omega) (by omega))

theorem peakPre (hr : 0 < r) (a : Pre r k r s) (L : Lift r (k,r) (k,r+1) s t) : High r k t := by
  obtain ⟨m,_,F⟩ := a
  intro j ne
  by_cases h : j = m
  · subst j
    obtain ⟨i,ik,im,go,u,um,ui,uk⟩ := recover k m ne
    have z := (F i im ik).2
    have := small k i
    rcases go with e|e
    · refine ⟨(i,1),L _ z _ (along (by omega) (by omega)) (far ik hr (by omega) (by omega) (by omega))
        (far ik (by omega) (by omega) (by omega) (by omega)),Or.inr (Or.inr ⟨i,ik,rfl,e,u,um,ui⟩)⟩
    rw [show r+2-r-gap k i = 1 by omega] at z
    refine ⟨(u,0),L _ z _ (first ui) ?_ ?_,?_⟩
    · simp [Low,d,valid,Nat.ne_of_gt hr,uk]
    · simp [Low,d,valid,uk];omega
    · -- A core point of the missing adjacent arm can return via depth 1.
      exact Or.inr (Or.inl ⟨u,rfl,um,uk⟩)
  refine ⟨(j,r+1),keep L (F _ h ne).1 (far ne hr (by omega) (by omega) (by omega))
    (far ne (by omega) (by omega) (by omega) (by omega)),Or.inl (Or.inl ?_)⟩
  exact ⟨rfl,by simp,by simp,by dsimp;omega⟩
end Four
