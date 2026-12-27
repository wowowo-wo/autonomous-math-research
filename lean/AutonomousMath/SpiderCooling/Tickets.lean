import Queue
namespace Cooling65.Packing

structure Ticket where
  length : Nat
  group : Nat
  task : Fin 7

def select (ys : List Ticket) (j a : Nat) :=
  (ys.filter fun y => decide (y.group=j ∧ y.task.val=a)).map Ticket.length

def acts (e : Nat) (z : Group) (j : Nat) (ys : List Ticket) : Prop :=
  (z.need=0 ∨ ∃ L∈select ys j 6, z.need≤L) ∧
  ∀ i : Fin 6, Steps e (z.gap i).low (select ys j i.val) (z.gap i).high

def Fits (e R : Nat) (B : Store) (ys : List Ticket) : Prop :=
  ∀ j, j<R → acts e (B j) j ys

def RegularStore (R : Nat) (B : Store) : Prop :=
  ∀ j, j<R → ∀ i, ((B j).gap i).low ≤ ((B j).gap i).high

def assignedOrder (R k : Nat) (ys : List Ticket) : Prop :=
  (∀ z∈ys, z.group<R → k≤z.group+4) ∧
  ys.Pairwise (fun y z => y.group<R → z.group<R → y.group+1 ≤ z.group+4)

variable {G B S : Store} {e R k : Nat} {xs : List Nat} {ys : List Ticket}

theorem stepPreserve (x y e L : Nat) (xs : List Nat) (le : x≤y) :
    Steps e x (L::xs) y ↔ Steps e (min y (Advance e x L)) xs y := by
  rw [←gapDecision _ _ _ _ le,capped,←gapDecision _ _ _ _ (Nat.min_le_left _ _)]

theorem selectOther (t : Ticket) (ys : List Ticket) (j a : Nat)
    (not : t.group≠j ∨ t.task.val≠a) : select (t::ys) j a=select ys j a := by
  have e : ¬(t.group=j ∧ t.task.val=a) := by omega
  simp [select,e]

theorem selectHere (t : Ticket) (ys : List Ticket) :
    select (t::ys) t.group t.task.val=t.length :: select ys t.group t.task.val := by
  simp [select]

theorem untouched (t : Ticket) (ys : List Ticket) (j : Nat) (z : Group) (ne : t.group≠j) :
    acts e z j (t::ys) ↔ acts e z j ys := by
  unfold acts
  simp only [selectOther t ys j _ (Or.inl ne)]

theorem consumed (t : Ticket) (ys : List Ticket) (z : Group)
    (reg : ∀ i, (z.gap i).low≤(z.gap i).high) :
    acts e z t.group (t::ys) ↔ acts e (takeArm e t.length z t.task) t.group ys := by
  unfold acts takeArm
  split
  · next hi =>
    let i : Fin 6 := ⟨t.task.val,hi⟩
    rw [selectOther t ys _ _ (Or.inr (by omega))]
    dsimp only
    apply and_congr_right
    intro _
    have same (j : Fin 6) (ne : j≠i) :
        select (t::ys) t.group j.val=select ys t.group j.val := by
      apply selectOther
      right; exact fun e => ne (Fin.ext e.symm)
    apply forall_congr'
    intro j
    by_cases eq : j=i
    · subst j
      simp only [show i=⟨t.task.val,hi⟩ from rfl,selectHere,ite_true]
      exact stepPreserve _ _ _ _ _ (reg i)
    rw [same _ eq,ite_eq_right eq]
  · next hi =>
    have eq : t.task.val=6 := by omega
    have ss := selectHere t ys
    rw [eq] at ss
    rw [ss]
    dsimp only
    apply and_congr
    · split
      · next ge =>
        exact iff_of_true (Or.inr ⟨_,by simp,ge⟩) (Or.inl rfl)
      · next lt =>
        simp only [List.mem_cons]
        constructor
        · rintro (eq|⟨L,a|a,b⟩)
          · exact Or.inl eq
          · omega
          exact Or.inr ⟨L,a,b⟩
        rintro (eq|⟨L,a,b⟩)
        · exact Or.inl eq
        exact Or.inr ⟨L,Or.inr a,b⟩
    exact forall_congr' (fun i => by rw [selectOther t ys _ _ (Or.inr (by omega))])

def spend (e : Nat) (B : Store) (t : Ticket) :=
  put B t.group (takeArm e t.length (B t.group) t.task)

theorem spendRetains (reg : RegularStore R B) (t : Ticket) : RegularStore R (spend e B t) := by
  intro j jr i
  unfold spend put
  split
  · next eq =>
    subst j
    unfold takeArm
    split
    · dsimp only; split
      · exact Nat.min_le_left _ _
      exact reg _ jr _
    exact reg _ jr _
  exact reg _ jr _

theorem spent (reg : RegularStore R B) (t : Ticket) :
    Fits e R B (t::ys) ↔ Fits e R (spend e B t) ys := by
  apply forall_congr'
  intro j
  apply forall_congr'
  intro jr
  unfold spend put
  split
  · next eq => subst j; exact consumed _ _ _ (reg _ jr)
  · next ne => exact untouched _ _ _ _ (Ne.symm ne)

theorem ignored (t : Ticket) (big : R≤t.group) :
    Fits e R B (t::ys) ↔ Fits e R B ys := by
  apply forall_congr'
  intro j
  apply forall_congr'
  intro jr
  exact untouched _ _ _ _ (by omega)

theorem done_iff : Fits e R B [] ↔ ∀ j, j<R → Done (B j) := by
  simp [Fits,acts,select,Steps,Done,eq_comm]

theorem schedule (reg : RegularStore R B) (ord : assignedOrder R k ys)
    (fit : Fits e R B ys) : Full e R k (ys.map Ticket.length) B := by
  induction ys generalizing B k with
  | nil => exact .finish (done_iff.mp fit)
  | cons t ys ih =>
    obtain ⟨ok,pw⟩ := ord
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp pw
    by_cases use : t.group<R
    · apply Full.serve t.task use (ok t (by simp) use)
      refine ih (spendRetains reg t) ⟨?_,rest⟩ ((spent reg t).mp fit)
      intro z hz zr
      have := first z hz use zr
      have := ok z (by simp [hz]) zr
      omega
    apply Full.discard
    exact ih reg ⟨fun z hz => ok z (by simp [hz]),rest⟩ ((ignored t (by omega)).mp fit)

theorem reconstruct (run : Full e R k xs B) (reg : RegularStore R B) :
    ∃ ys, ys.map Ticket.length = xs ∧ assignedOrder R k ys ∧ Fits e R B ys := by
  induction run with
  | finish d => exact ⟨[],rfl,⟨by simp,by simp⟩,done_iff.mpr d⟩
  | @discard k B L ys _ ih =>
    obtain ⟨zs,eq,⟨ok,pw⟩,fit⟩ := ih reg
    let t : Ticket := ⟨L,R,6⟩
    refine ⟨t::zs,by simp [t,eq],⟨?_,List.pairwise_cons.mpr ⟨?_,pw⟩⟩,
      (ignored t (Nat.le_refl _)).mpr fit⟩
    · intro z hz zr
      rcases List.mem_cons.mp hz with rfl|mem
      · change R<R at zr; omega
      exact ok z mem zr
    intro z hz tr; change R<R at tr; omega
  | @serve k B L ys j a jr back _ ih =>
    let t : Ticket := ⟨L,j,a⟩
    obtain ⟨zs,eq,⟨ok,pw⟩,fit⟩ := ih (spendRetains (e:=e) reg t)
    refine ⟨t::zs,by simp [t,eq],⟨?_,List.pairwise_cons.mpr ⟨?_,pw⟩⟩,(spent reg t).mpr fit⟩
    · intro z hz zr
      rcases List.mem_cons.mp hz with rfl|mem
      · exact back
      have := ok z mem zr
      omega
    intro z hz tr zr
    have := ok z hz zr
    change j+1 ≤ _
    omega

theorem assignment_iff (reg : RegularStore R B) :
    test B e R (R+xs.length+1) 0 xs (fun _ => empty)=true ↔
    ∃ ys, ys.map Ticket.length=xs ∧ assignedOrder R 0 ys ∧ Fits e R B ys := by
  rw [test_iff]
  constructor
  · exact fun h => reconstruct h reg
  rintro ⟨ys,rfl,ord,fit⟩
  exact schedule reg ord fit

#print axioms assignment_iff
end Cooling65.Packing

