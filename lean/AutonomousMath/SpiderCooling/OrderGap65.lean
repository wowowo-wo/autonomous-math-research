import GapCover65
namespace Cooling65.Packing

theorem sortedEq65 {l t : List Nat} (p : l.Perm t) (h : t.Pairwise (· ≤ ·)) :
    sorted l=t :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ => Nat.le_antisymm) (sortedOrder _) h
    ((sortedPerm l).trans p)

theorem idleSteps65 (e x : Nat) (l : List Nat) : Steps e x l x := by
  induction l with
  | nil => rfl
  | cons a l ih => exact ⟨x,Or.inl rfl,ih⟩

theorem coverSteps65 (e : Nat) (s : Nat → Seg) (len : Nat → Nat)
    (ids : List Nat) (x y : Nat) (le : x≤y)
    (cover : ∀ v, x≤v → v<y → ∃ a∈ids, v∈block (s a) ∧ (s a).x+2*(s a).w-1+e≤len a) :
    ∃ l, l.Perm (ids.map len) ∧ Steps e x l y := by
  induction d : y-x using Nat.strongRecOn generalizing x ids with
  | ind d ih =>
    by_cases eq : x=y
    · have t : x=y := by omega
      subst y
      exact ⟨_,List.Perm.refl _,idleSteps65 _ _ _⟩
    obtain ⟨a,m,z,c⟩ := cover x (Nat.le_refl _) (by omega)
    have h := blockMem.mp z
    unfold Seg.stop at h
    let u := min y (s a).stop
    have lt : x<u := by unfold u Seg.stop;omega
    have bd : u≤y := Nat.min_le_left _ _
    have fit : x+2*(u-x)-1+e≤len a := by unfold u Seg.stop;omega
    have rem (v : Nat) (l : u≤v) (r : v<y) :
        ∃ i∈ids.erase a, v∈block (s i) ∧ (s i).x+2*(s i).w-1+e≤len i := by
      obtain ⟨i,t,p,q⟩ := cover v (by omega) r
      have ne : i≠a := by
        intro eq;subst i
        have := (blockMem.mp p).2
        unfold u at l;omega
      exact ⟨i,(List.mem_erase_of_ne ne).mpr t,p,q⟩
    obtain ⟨l,perm,step⟩ := ih (y-u) (by omega) (ids.erase a) u bd rem rfl
    exact ⟨len a::l,(List.Perm.cons _ perm).trans ((List.perm_cons_erase m).map len).symm,
      u,Or.inr ⟨lt,fit⟩,step⟩

#print axioms coverSteps65
end Cooling65.Packing
