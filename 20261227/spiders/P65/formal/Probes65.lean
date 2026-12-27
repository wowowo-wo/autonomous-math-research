import Cooling65
namespace Cooling65.Packing

-- A row is a disjunction of constants and old-table addresses.
abbrev Query65 := Bool ⊕ Nat

def ask65 (N : Nat) (x : State) : Query65 := .inr (idx N x)

def fetch65 (T : List Bool) : Query65 → Bool
  | .inl b => b
  | .inr i => T[i]?.getD false

def row65 (M : Factory) (e R N : Nat) : Nat → Nat → Pos → List Nat → Store → List Query65
  | 0,_,_,_,_ => []
  | fuel+1,k,p,xs,S =>
    ((M.options p).map fun item => if k<R ∧ Done (S 3) then
      ask65 N ⟨fuel,k+1,item.2,xs.length,pushFront item.1 S⟩ else .inl false) ++
    match xs with
    | [] => [.inl (M.final p && decide (k=R ∧ ∀ i : Fin 4, Done (S i)))]
    | L::ys => ask65 N ⟨fuel,k,p,ys.length,S⟩ ::
      (pairs65 (List.finRange 4) (List.finRange 7)).map (fun z =>
        if z.1.val<k then ask65 N ⟨fuel,k,p,ys.length,put S z.1 (takeArm e L (S z.1) z.2)⟩
        else .inl false)

theorem rowWidth65 (M : Factory) (e R N fuel k : Nat) (p : Pos) (xs : List Nat) (S : Store) :
    (row65 M e R N fuel k p xs S).length ≤ candidates M p := by
  cases fuel with
  | zero => simp [row65]
  | succ f =>
    cases xs <;> simp [row65,candidates,List.length_finRange] <;> omega

theorem rowEq65 (M : Factory) (e R N fuel k : Nat) (p : Pos) (xs : List Nat)
    (S : Store) (T : List Bool) :
    (row65 M e R N fuel k p xs S).any (fetch65 T) =
      update M e R (tableRead N T) fuel k p xs S := by
  cases fuel with
  | zero => rfl
  | succ f =>
    simp only [row65.eq_def,update.eq_def,List.any_append]
    apply orEq
    · by_cases b : k<R ∧ Done (S 3)
      · simp [b,List.any_map,Function.comp_def,ask65,tableRead,lookup,fetch65]
      simp [b,List.any_map,Function.comp_def,fetch65]
    cases xs with
    | nil => simp [fetch65]
    | cons a l =>
      rw [List.any_cons]
      apply orEq rfl
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true,List.mem_map,Bool.and_eq_true,decide_eq_true_eq]
      constructor
      · rintro ⟨_,⟨⟨i,j⟩,m,rfl⟩,h⟩
        obtain ⟨u,v⟩ := memPairs65.mp m
        split at h
        · next t => exact ⟨i,u,t,j,v,h⟩
        contradiction
      rintro ⟨i,u,t,j,v,h⟩
      exact ⟨_,⟨(i,j),memPairs65.mpr ⟨u,v⟩,rfl⟩,by simp only [ite_eq_left t];exact h⟩

#print axioms rowEq65
#print axioms rowWidth65
end Cooling65.Packing
