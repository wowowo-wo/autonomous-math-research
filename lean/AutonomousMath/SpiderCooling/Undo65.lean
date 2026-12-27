import Forward65
namespace Cooling65.Packing

theorem linkIds65 {ids : List Nat} {ys : List Ticket} {len : Nat → Nat}
    (nd : ids.Nodup) (eq : ys.map Ticket.length=ids.map len) :
    ∃ z : Nat → Ticket, ys=ids.map z ∧ ∀ i∈ids, (z i).length=len i := by
  induction ids generalizing ys with
  | nil =>
    simp at eq
    exact ⟨fun _ => ⟨0,0,0⟩,eq,by simp⟩
  | cons a l ih =>
    cases ys with
    | nil => simp at eq
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at eq
      obtain ⟨n,t⟩ := List.nodup_cons.mp nd
      obtain ⟨z,rfl,w⟩ := ih t eq.2
      let f := fun i => if i=a then y else z i
      have keep (i : Nat) (m : i∈l) : f i=z i := by
        have ne : i≠a := by intro e;subst i;contradiction
        exact ite_eq_right ne
      refine ⟨f,?_,?_⟩
      · rw [List.map_cons,List.map_congr_left keep]
        simp [f]
      intro i m
      rcases List.mem_cons.mp m with rfl|u
      · simpa [f] using eq.1
      rw [keep i u];exact w i u

def GapPlan65 (ids : List Nat) (e x y : Nat) (len : Nat → Nat) (s : Nat → Seg) :=
  (∀ a∈ids, x≤(s a).x ∧ (s a).stop≤y ∧
    ((s a).w=0 ∨ (s a).x+2*(s a).w-1+e≤len a)) ∧
  (∀ a∈ids, ∀ b∈ids, a≠b → Apart (s a) (s b)) ∧
  ∀ v, x≤v → v<y → ∃ a∈ids, v∈block (s a)

theorem stepsPlan65 {ids : List Nat} {e x y : Nat} {len : Nat → Nat}
    (nd : ids.Nodup) (p : Steps e x (ids.map len) y) : ∃ s, GapPlan65 ids e x y len s := by
  induction ids generalizing x with
  | nil =>
    simp [Steps] at p
    exact ⟨fun _ => ⟨0,0⟩,by simp [GapPlan65,p]⟩
  | cons a l ih =>
    rw [List.map_cons,Steps] at p
    obtain ⟨z,t,hz⟩ := p
    obtain ⟨n,u⟩ := List.nodup_cons.mp nd
    obtain ⟨s,f,d,c⟩ := ih u hz
    have zy := ((greedy _ _ _ _).mp hz).1
    let g := fun i => if i=a then (⟨x,z-x⟩ : Seg) else s i
    have eq : g a=⟨x,z-x⟩ := by simp [g]
    have rest (i : Nat) (m : i∈l) : g i=s i := by
      have ne : i≠a := by intro e;subst i;contradiction
      exact ite_eq_right ne
    have apart (i : Nat) (m : i∈l) : Apart (g a) (g i) := by
      rw [eq,rest i m]
      have := (f i m).1
      exact Or.inr (Or.inr (Or.inl (by simp only [Seg.stop];omega)))
    refine ⟨g,?_,?_,?_⟩
    · intro i m
      rcases List.mem_cons.mp m with rfl|b
      · rw [eq];simp only [Seg.stop];omega
      rw [rest i b]
      exact ⟨Nat.le_trans (by omega) (f i b).1,(f i b).2⟩
    · intro i m j v ne
      rcases List.mem_cons.mp m with rfl|b
      · rcases List.mem_cons.mp v with rfl|r
        · contradiction
        exact apart _ r
      rcases List.mem_cons.mp v with rfl|r
      · exact (apart _ b).symm
      rw [rest i b,rest j r];exact d _ b _ r ne
    intro v lo hi
    by_cases w : v<z
    · exact ⟨a,by simp,by rw [eq,blockMem];simp only [Seg.stop];omega⟩
    obtain ⟨i,m,b⟩ := c v (by omega) hi
    exact ⟨i,List.mem_cons_of_mem _ m,by rw [rest i m];exact b⟩

#print axioms linkIds65
#print axioms stepsPlan65
end Cooling65.Packing
