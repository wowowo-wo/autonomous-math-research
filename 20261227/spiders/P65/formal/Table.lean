import Decode
namespace Cooling65.Packing

abbrev Oracle := Nat → Nat → Pos → List Nat → Store → Bool

def update (M : Factory) (e R : Nat) (read : Oracle) : Oracle
  | 0,_,_,_,_ => false
  | fuel+1,k,p,xs,S =>
    (decide (k<R ∧ Done (S 3)) && (M.options p).any (fun item =>
      read fuel (k+1) item.2 xs (pushFront item.1 S))) ||
    match xs with
    | [] => M.final p && decide (k=R ∧ ∀ i : Fin 4, Done (S i))
    | L::ys => read fuel k p ys S ||
      (List.finRange 4).any (fun i =>
        decide (i.val < k) && (List.finRange 7).any (fun a =>
          read fuel k p ys (put S i (takeArm e L (S i) a))))

def tableRead (N : Nat) (T : List Bool) : Oracle :=
  fun f k p xs S => lookup N T ⟨f,k,p,xs.length,S⟩

def fill (M : Factory) (e R N : Nat) (all : List Nat) (T : List Bool) : List Bool :=
  tab N fun x => update M e R (tableRead N T) x.fuel x.k x.p
    (all.drop (all.length-x.remaining)) x.S

def build (M : Factory) (e R N : Nat) (all : List Nat) : Nat → List Bool
  | 0 => []
  | n+1 => fill M e R N all (build M e R N all n)

theorem anyEq {X : Type} {f g : X → Bool} (L : List X)
    (eq : ∀ a∈L, f a=g a) : L.any f=L.any g := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.any_cons,List.any_cons,eq a (by simp),ih (fun i hi => eq i (by simp [hi]))]

variable {N R k n fuel : Nat} {M : Factory} {p : Pos} {S : Store} {all xs : List Nat}

theorem orEq {a b c d : Bool} (x : a=c) (y : b=d) : (a||b)=(c||d) := by rw [x,y]

theorem cell (e : Nat) (fac : BoundedFactory N M) (rn : R≤N)
    (h : Safe N ⟨fuel,k,p,xs.length,S⟩) (suf : ∃ pre, all=pre++xs) (nf : fuel≤n) :
    tableRead N (build M e R N all n) fuel k p xs S=online M e R fuel k p xs S := by
  induction n generalizing fuel k p xs S with
  | zero =>
    have : fuel=0 := by omega
    subst fuel; simp [tableRead,lookup,build,online]
  | succ n ih =>
    have drop : all.drop (all.length-xs.length)=xs := by
      obtain ⟨pre,eq⟩ := suf
      rw [eq,List.length_append,Nat.add_sub_cancel,List.drop_left]
    unfold tableRead
    rw [build,fill,tab_lookup h]
    dsimp only
    rw [drop]
    cases fuel with
    | zero => simp [update,online]
    | succ fuel =>
      rw [online.eq_def,update.eq_def]
      apply orEq
      · by_cases lt : k<R
        · apply congrArg (fun b => decide (k<R ∧ Done (S 3)) && b)
          apply anyEq
          rintro ⟨z,t⟩ mem
          exact ih (loadSafe fac h (by omega) mem) suf (by omega)
        simp [lt]
      cases xs with
      | nil => rfl
      | cons L ys =>
        have sy : ∃ pre, all=pre++ys := by
          obtain ⟨pre,eq⟩ := suf
          exact ⟨pre++[L],by simp [eq]⟩
        apply orEq
        · exact ih (skipSafe h) sy (by omega)
        apply anyEq
        intro i _
        apply congrArg (fun b => decide (i.val<k) && b)
        apply anyEq
        intro a _
        exact ih (spendSafe h e L i a) sy (by omega)

def bottomUp (M : Factory) (e R N : Nat) (p : Pos) (xs : List Nat) :=
  let fuel := R+xs.length+1
  tableRead N (build M e R N xs fuel) fuel 0 p xs (fun _ => empty)

theorem bottomUp_iff (e : Nat) (fac : BoundedFactory N M) (cap : R+xs.length+1≤N)
    (px : p.1≤N) (py : p.2≤N) (reg : ∀ G, Trace M G R 0 p → RegularStore R G) :
    bottomUp M e R N p xs=true ↔
      ∃ G, Trace M G R 0 p ∧ ∃ ys, ys.map Ticket.length=xs ∧
        assignedOrder R 0 ys ∧ Fits e R G ys := by
  have eq := cell (all:=xs) e fac (R:=R) (by omega)
    (initSafe p xs R cap px py) ⟨[],rfl⟩ (Nat.le_refl _)
  unfold bottomUp
  rw [eq,onlineAssignments reg]

theorem layerSize (M : Factory) (e R N : Nat) (xs : List Nat) (T : List Bool) :
    (fill M e R N xs T).length=(N+1)^57 := by simp [fill,tab]

#print axioms bottomUp_iff
end Cooling65.Packing

