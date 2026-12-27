import Probes65
namespace Cooling65.Packing

-- The second component counts pattern matches on the old table, including nil.
def scan65 : List Bool → Nat → Bool × Nat
  | [],_ => (false,1)
  | b::_,0 => (b,1)
  | _::T,i+1 => let u := scan65 T i; (u.1,u.2+1)

theorem scanSpec65 (T : List Bool) (i : Nat) :
    (scan65 T i).1=T[i]?.getD false ∧ (scan65 T i).2≤T.length+1 := by
  induction T generalizing i with
  | nil => simp [scan65]
  | cons a t ih =>
    cases i with
    | zero => simp [scan65]
    | succ i => simp [scan65,(ih i).1,(ih i).2]

def evalRow65 (T : List Bool) : List Query65 → Bool × Nat
  | [] => (false,0)
  | q::l =>
    let a := match q with
      | .inl b => (b,0)
      | .inr i => scan65 T i
    let z := evalRow65 T l
    (a.1 || z.1,a.2+z.2)

theorem evalSpec65 (T : List Bool) (l : List Query65) :
    (evalRow65 T l).1=l.any (fetch65 T) ∧
    (evalRow65 T l).2≤l.length*(T.length+1) := by
  induction l with
  | nil => simp [evalRow65]
  | cons a l ih =>
    cases a with
    | inl b =>
      simp only [evalRow65,List.any_cons,fetch65,ih.1,List.length_cons,Nat.succ_mul]
      exact ⟨trivial,by omega⟩
    | inr i =>
      have := (scanSpec65 T i).2
      simp only [evalRow65,List.any_cons,fetch65,ih.1,List.length_cons,Nat.succ_mul,(scanSpec65 T i).1]
      exact ⟨trivial,by omega⟩

def stage65 (M : Factory) (e r N : Nat) (xs : List Nat) (T : List Bool) :=
  let rows := (List.range ((N+1)^57)).map fun i =>
    let x := unpack N i
    evalRow65 T (row65 M e r N x.fuel x.k x.p (xs.drop (xs.length-x.remaining)) x.S)
  (rows.map Prod.fst,(rows.map Prod.snd).sum)

theorem stageEq65 (M : Factory) (e r N : Nat) (xs : List Nat) (T : List Bool) :
    (stage65 M e r N xs T).1=fill M e r N xs T := by
  simp only [stage65,List.map_map,fill,tab,Function.comp_def]
  apply List.map_congr_left
  intro i _
  rw [(evalSpec65 _ _).1,rowEq65]

theorem stageBound65 (L R : Track) (e r N : Nat) (xs : List Nat) (T : List Bool) :
    (stage65 (factory L R e N) e r N xs T).2≤
      (N+1)^57 * (((N+1)^4+29)*(T.length+1)) := by
  simp only [stage65,List.map_map]
  apply Nat.le_trans (sumBound65 _ _ (((N+1)^4+29)*(T.length+1)) ?_)
  · simp
  intro i _
  simp only [Function.comp_apply]
  exact Nat.le_trans (evalSpec65 _ _).2 (Nat.mul_le_mul_right _
    (Nat.le_trans (rowWidth65 _ _ _ _ _ _ _ _ _) (requests _)))

def measured65 (M : Factory) (e r N : Nat) (xs : List Nat) : Nat → List Bool × Nat
  | 0 => ([],0)
  | m+1 =>
    let old := measured65 M e r N xs m
    let next := stage65 M e r N xs old.1
    (next.1,old.2+next.2)

theorem measuredEq65 (M : Factory) (e r N : Nat) (xs : List Nat) (m : Nat) :
    (measured65 M e r N xs m).1=build M e r N xs m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [measured65,stageEq65,ih,build]

theorem measuredBound65 (L R : Track) (e r N : Nat) (xs : List Nat) (m : Nat) :
    (measured65 (factory L R e N) e r N xs m).2≤
      m * ((N+1)^57 * (((N+1)^4+29)*((N+1)^57+1))) := by
  let M := factory L R e N
  induction m with
  | zero => simp [measured65]
  | succ m ih =>
    rw [measured65,Nat.succ_mul]
    have bd : (measured65 M e r N xs m).1.length≤(N+1)^57 := by
      rw [measuredEq65]
      cases m <;> simp [build,layerSize]
    exact Nat.add_le_add ih (Nat.le_trans (stageBound65 _ _ _ _ _ _ _)
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right bd 1))))

#print axioms measuredEq65
#print axioms measuredBound65
end Cooling65.Packing
