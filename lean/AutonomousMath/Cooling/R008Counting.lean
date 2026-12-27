import R008Dynamics
namespace Cooling63
variable {V : Type} (G : Space V)

def CoverBound (N : Nat) : Prop :=
  ∃ code : V → Nat, (∀ v, code v < N) ∧ ∀ v w, code v = code w → v = w

def Propagated (f : Nat → V) (j : Nat) (x : V) : Prop :=
  (∀ i, i < j → j ≤ i + G.d (f i) x) ∧ ∃ i, i < j ∧ i + G.d (f i) x = j

theorem prop_exists {f : Nat → V} {q : Nat} (w : Witness G.d q f)
    (j : Nat) (lo : 0 < j) (hi : j+1 < q) : ∃ x, Propagated G f j x := by
  let P := fun z => ∃ i, i < j ∧ i + G.d (f i) z < j
  have src : P (f 0) := ⟨0,lo,by rw [G.self]; omega⟩
  have sink : ¬ P (f (q-1)) := by
    rintro ⟨i,ij,e⟩
    have := w i (q-1) (by omega) (by omega)
    omega
  obtain ⟨z,x,⟨i,ij,di⟩,nx,zx⟩ := G.cut P ⟨_,src⟩ ⟨_,sink⟩
  have far (a : Nat) (aj : a < j) : j ≤ a + G.d (f a) x :=
    Nat.le_of_not_gt (fun e => nx ⟨a,aj,e⟩)
  have := G.tri (f i) z x
  have := far i ij
  exact ⟨x,far,i,ij,by omega⟩

theorem prop_disjoint {f : Nat → V} {q j : Nat} (w : Witness G.d q f)
    (hi : j+1 < q) (a : Nat) (aq : a < q) : ¬ Propagated G f j (f a) := by
  rintro ⟨far,i,ij,eq⟩
  by_cases lt : a < j
  · have := far a lt
    rw [G.self] at this
    omega
  have := w i a (by omega) aq
  omega

theorem prop_inj {f : Nat → V} {i j : Nat} {x : V}
    (a : Propagated G f i x) (b : Propagated G f j x) : i = j := by
  obtain ⟨ai,u,ui,eu⟩ := a
  obtain ⟨bj,v,vj,ev⟩ := b
  by_cases lt : i<j
  · have := bj u (by omega)
    omega
  have := ai v (by omega)
  omega

theorem pigeon {X : Type} {q N : Nat} (cover : CoverBound (V:=X) N)
    (g : Nat → X) (inj : ∀ i j, i < q → j < q → g i = g j → i = j) : q ≤ N := by
  obtain ⟨code,bd,cinj⟩ := cover
  let l := (List.range q).map (fun i => code (g i))
  have aux (L : List Nat) (nd : L.Nodup) (lim : ∀ i ∈ L, i < q) :
      (L.map (fun i => code (g i))).Nodup := by
    induction L with
    | nil => simp
    | cons a L ih =>
      obtain ⟨na,nd⟩ := List.nodup_cons.mp nd
      simp only [List.map_cons,List.nodup_cons]
      refine ⟨?_,ih nd (fun i h => lim i (by simp [h]))⟩
      intro mem
      obtain ⟨i,hi,e⟩ := List.mem_map.mp mem
      have := inj i a (lim i (by simp [hi])) (lim a (by simp)) (cinj _ _ e)
      exact na (this ▸ hi)
  have nd : l.Nodup := aux _ List.nodup_range (fun _ h => List.mem_range.mp h)
  have sub : l ⊆ List.range N := by
    intro x hx
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (bd _)
  simpa [l] using nd.length_le_of_subset sub

theorem count {q N : Nat} (cover : CoverBound (V:=V) N) {f : Nat → V}
    (w : Witness G.d q f) : 2*q ≤ N+2 := by
  classical
  have pr (i : Nat) : ∃ x, i+2 < q → Propagated G f (i+1) x := by
    by_cases e : i+2 < q
    · obtain ⟨x,hx⟩ := prop_exists G w (i+1) (by omega) e
      exact ⟨x,fun _ => hx⟩
    exact ⟨f 0,fun h => False.elim (e h)⟩
  let p := fun i => Classical.choose (pr i)
  have hp (i : Nat) : i+2 < q → Propagated G f (i+1) (p i) := Classical.choose_spec (pr i)
  let g := fun i => if i<q then f i else p (i-q)
  have sep (i j : Nat) (ij : i<j) (b : j < 2*q-2) : g i ≠ g j := by
    intro e
    by_cases jq : j<q
    · simp only [g,ite_eq_left jq,ite_eq_left (show i<q by omega)] at e
      have := w i j ij jq
      rw [e,G.self] at this
      omega
    by_cases iq : i<q
    · simp only [g,ite_eq_left iq,ite_eq_right jq] at e
      have := hp (j-q) (by omega)
      rw [← e] at this
      exact prop_disjoint G w (by omega) i iq this
    simp only [g,ite_eq_right iq,ite_eq_right jq] at e
    have a := hp (i-q) (by omega)
    rw [e] at a
    have := prop_inj G a (hp (j-q) (by omega))
    omega
  have : 2*q-2 ≤ N := by
    apply pigeon cover g
    intro i j hi hj eq
    by_cases lt : i<j
    · exact False.elim (sep i j lt hj eq)
    by_cases gt : j<i
    · exact False.elim (sep j i gt hi eq.symm)
    omega
  omega

#print axioms count
end Cooling63
