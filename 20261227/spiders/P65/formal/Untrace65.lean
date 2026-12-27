import Route65
namespace Cooling65.Packing

variable {L R : Track} {e N : Nat} {G : Store} {r k : Nat} {p : Pos}

theorem traceDomain65 (t : Trace (factory L R e N) G r k p) :
    (k=r ∧ p=lastPos L R) ∨ (k<r ∧ p.1≤L.n ∧ p.2≤R.n) := by
  cases t with
  | finish f => exact Or.inl ⟨rfl,of_decide_eq_true f⟩
  | load lt mem _ =>
    refine Or.inr ⟨lt,?_⟩
    rcases (optionBounds mem).2 with ⟨u,v,_⟩|⟨_,w,_⟩
    · exact ⟨u,v⟩
    unfold ValidChoice Block at w
    omega

theorem routeTail65 (t : Trace (factory L R e N) G (r+1) k p) (lo : k≤r) :
    ∃ src dest : Nat → Pos, dest k=p ∧
      G r=tailJob L R (dest r) ∧
      ∀ i, k≤i → i<r → ValidChoice L R (dest i) (src i) (dest (i+1)) ∧
        G i=splitJob L R e (dest i) (src i) (dest (i+1)) := by
  induction d : r-k generalizing k p with
  | zero =>
    have same : k=r := by omega
    subst k
    cases t with
    | @load _ q _ _ mem rest =>
      have endq : q=lastPos L R := ((traceDomain65 rest).resolve_right (by omega)).2
      rcases (optionBounds mem).2 with ⟨_,_,z,_⟩|⟨_,w,_⟩
      · exact ⟨fun _ => (0,0),fun _ => p,rfl,z,fun _ _ _ => by omega⟩
      have b := w.2.2.1.2.1
      rw [endq] at b
      simp [lastPos] at b; omega
  | succ d ih =>
    cases t with
    | finish _ => omega
    | @load _ q _ _ mem rest =>
      have bound := ((traceDomain65 rest).resolve_left (by omega)).2.1
      rcases (optionBounds mem).2 with ⟨_,_,_,eq⟩|⟨x,w,z⟩
      · rw [eq] at bound
        simp [lastPos] at bound; omega
      obtain ⟨s,v,a,b,c⟩ := ih rest (by omega) (by omega)
      refine ⟨fun i => if i=k then x else s i,fun i => if i=k then p else v i,
        by simp,by simpa [show r≠k by omega] using b,?_⟩
      intro i l h
      by_cases eq : i=k
      · subst i
        simpa [a] using And.intro w z
      simpa [eq,show i+1≠k by omega] using c i (by omega) h

theorem routeOfTrace65 (t : Trace (factory L R e N) G (r+1) 0 (0,0)) :
    ∃ U : Route65 L R r, ∀ i, i≤r → G i=U.item e i := by
  obtain ⟨s,v,a,b,c⟩ := routeTail65 t (Nat.zero_le _)
  refine ⟨⟨s,v,a,fun i h => (c i (Nat.zero_le _) h).1⟩,?_⟩
  intro i hi
  by_cases lt : i<r
  · rw [Route65.item,ite_eq_left lt]
    exact (c i (Nat.zero_le _) lt).2
  have eq : i=r := by omega
  subst i
  exact b.trans (by simp [Route65.item])

#print axioms routeOfTrace65
end Cooling65.Packing
