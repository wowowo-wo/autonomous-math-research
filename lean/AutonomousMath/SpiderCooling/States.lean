import Online
namespace Cooling65.Packing

def Small (N : Nat) (z : Group) :=
  z.need≤N ∧ ∀ i, (z.gap i).low≤N ∧ (z.gap i).high≤N

def BoundedFactory (N : Nat) (M : Factory) :=
  ∀ p, p.1≤N → p.2≤N → (M.options p).length ≤ (N+1)^4 ∧
    ∀ z q, (z,q) ∈ M.options p → Small N z ∧ q.1≤N ∧ q.2≤N

structure State where
  fuel : Nat
  k : Nat
  p : Pos
  remaining : Nat
  S : Store

structure Safe (N : Nat) (x : State) : Prop where
  fuel : x.fuel ≤ N
  k : x.k ≤ N
  px : x.p.1 ≤ N
  py : x.p.2 ≤ N
  rem : x.remaining ≤ N
  small : ∀ i, Small N (x.S i)
  blank : ∀ i, 4 ≤ i → x.S i=empty

def slotField (z : Group) (i : Nat) : Nat :=
  if h : i < 6 then (z.gap ⟨i,h⟩).low
  else if k : i < 12 then (z.gap ⟨i-6,by omega⟩).high
  else z.need

def field (x : State) (i : Nat) : Nat :=
  if i=0 then x.fuel else if i=1 then x.k else if i=2 then x.p.1
  else if i=3 then x.p.2 else if i=4 then x.remaining
  else slotField (x.S ((i-5)%4)) ((i-5)/4)

variable {N : Nat} {x y : State}
theorem field_bound (h : Safe N x) (i : Nat) : field x i ≤ N := by
  unfold field
  split
  · exact h.fuel
  split
  · exact h.k
  split
  · exact h.px
  split
  · exact h.py
  split
  · exact h.rem
  unfold slotField
  split
  · exact ((h.small _).2 _).1
  split
  · exact ((h.small _).2 _).2
  exact (h.small _).1

theorem slot_inj {z z' : Group} (h : ∀ i, i<13 → slotField z i=slotField z' i) :
    z=z' := by
  have ne : z.need=z'.need := by simpa [slotField] using h 12 (by decide)
  have gp : z.gap=z'.gap := by
    funext i
    have low := h i.val (by omega)
    simp [slotField,i.isLt] at low
    have high := h (i.val+6) (by omega)
    simp [slotField, show ¬ i.val+6<6 by omega, show i.val+6<12 by omega] at high
    have ext (a b : Gap) (l : a.low=b.low) (u : a.high=b.high) : a=b := by
      cases a; cases b; simp_all
    exact ext _ _ low high
  cases z; cases z'; simp_all

theorem field_inj (hx : Safe N x) (hy : Safe N y)
    (h : ∀ i, i<57 → field x i=field y i) : x=y := by
  have fuel : x.fuel=y.fuel := h 0 (by decide)
  have k : x.k=y.k := h 1 (by decide)
  have p : x.p=y.p := Prod.ext (h 2 (by decide)) (h 3 (by decide))
  have r : x.remaining=y.remaining := h 4 (by decide)
  have slots : x.S=y.S := by
    funext j
    by_cases sm : j<4
    · apply slot_inj
      intro a ha
      let i := 5+4*a+j
      have eq := h i (by unfold i;omega)
      have p1 : (i-5)%4 = j := by unfold i;omega
      have p2 : (i-5)/4 = a := by unfold i;omega
      have big : 5≤i := by unfold i;omega
      simp only [field,ite_eq_right (show i≠0 by omega),ite_eq_right (show i≠1 by omega),
        ite_eq_right (show i≠2 by omega),ite_eq_right (show i≠3 by omega),
        ite_eq_right (show i≠4 by omega),p1,p2] at eq
      exact eq
    rw [hx.blank j (by omega),hy.blank j (by omega)]
  cases x; cases y
  simp_all

def key (N : Nat) (x : {x : State // Safe N x}) : Word N 57 :=
  fun i => ⟨field x.val i.val,Nat.lt_succ_of_le (field_bound x.property _)⟩

theorem stateCount (N : Nat) :
    Cooling63.CoverBound (V:={x : State // Safe N x}) ((N+1)^57) := by
  refine ⟨fun x => encode N 57 (key N x), fun _ => encBound _ _ _, ?_⟩
  intro a b eq
  have e := encInj N _ (key N a) (key N b) eq
  exact Subtype.ext (field_inj a.property b.property
    (fun i hi => congrArg Fin.val (congrFun e ⟨i,hi⟩)))

theorem emptySmall (N : Nat) : Small N empty := by simp [Small,empty]

theorem takeSmall {z : Group} (h : Small N z) (e L : Nat) (a : Fin 7) :
    Small N (takeArm e L z a) := by
  unfold takeArm
  split
  · next hi =>
    refine ⟨h.1,?_⟩
    intro i
    dsimp only
    split
    · exact ⟨Nat.le_trans (Nat.min_le_left _ _) ((h.2 _).2),(h.2 _).2⟩
    exact h.2 _
  refine ⟨?_,h.2⟩
  dsimp only; split
  · omega
  exact h.1

theorem initSafe (p : Pos) (xs : List Nat) (R : Nat) (cap : R+xs.length+1 ≤ N)
    (px : p.1≤N) (py : p.2≤N) :
    Safe N ⟨R+xs.length+1,0,p,xs.length,fun _ => empty⟩ :=
  ⟨cap,Nat.zero_le _,px,py,show xs.length≤N by omega,fun _ => emptySmall _,fun _ _ => rfl⟩

theorem loadSafe {M : Factory} (fac : BoundedFactory N M)
    {fuel k r : Nat} {p q : Pos} {S : Store} {z : Group}
    (h : Safe N ⟨fuel+1,k,p,r,S⟩) (kn : k<N) (item : (z,q)∈M.options p) :
    Safe N ⟨fuel,k+1,q,r,pushFront z S⟩ := by
  obtain ⟨small,px,py⟩ := (fac p h.px h.py).2 z q item
  refine ⟨Nat.le_trans (Nat.le_succ _) h.fuel,kn,px,py,h.rem,?_,?_⟩
  · intro i; dsimp only [pushFront]
    split
    · exact small
    split
    · exact h.small _
    exact emptySmall _
  intro i hi
  simp [pushFront,show i≠0 by omega,show ¬i<4 by omega]

theorem skipSafe {fuel k r : Nat} {p : Pos} {S : Store}
    (h : Safe N ⟨fuel+1,k,p,r+1,S⟩) : Safe N ⟨fuel,k,p,r,S⟩ :=
  ⟨Nat.le_trans (Nat.le_succ _) h.fuel,h.k,h.px,h.py,Nat.le_trans (Nat.le_succ _) h.rem,
    h.small,h.blank⟩

theorem spendSafe {fuel k r : Nat} {p : Pos} {S : Store}
    (h : Safe N ⟨fuel+1,k,p,r+1,S⟩) (e L : Nat) (i : Fin 4) (a : Fin 7) :
    Safe N ⟨fuel,k,p,r,put S i (takeArm e L (S i) a)⟩ := by
  have u := skipSafe h
  refine ⟨u.fuel,u.k,u.px,u.py,u.rem,?_,?_⟩
  · intro j
    dsimp only [put]
    split
    · exact takeSmall (h.small _) _ _ _
    exact h.small _
  intro j hj
  dsimp only [put]
  rw [ite_eq_right (show j≠i.val by omega)]
  exact h.blank j hj

#print axioms stateCount
end Cooling65.Packing

