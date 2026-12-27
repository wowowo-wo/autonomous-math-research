import Spider
namespace Cooling65
open Cooling63
variable (S : Spider) (q : Nat)

def bot (t x : Nat) := if x=0 then 2*t else 2*t+1-2*x
def top (t x : Nat) := if x=0 then 2*t else 2*t+2*x-1

theorem cut {f : Nat → Point S} (h : Witness (D S) q f) :
    ∃ u, u ≤ 2*q ∧ ∀ i, i<q →
      (A S (f i)=0 → u=2*stamp q i) ∧
      (A S (f i)>0 → floorAt u (stamp q i) ≤ X S (f i)) := by
  let a := fun i => bot (stamp q i) (X S (f i))
  let b := fun i => top (stamp q i) (X S (f i))
  let J := 0 :: (List.range q).map a
  have nz : J ≠ [] := by simp [J]
  have ab (i j : Nat) (iq : i<q) (jq : j<q) : a i ≤ b j := by
    unfold a b bot top
    by_cases e : i=j
    · subst j; split <;> omega
    have := (allPairs S q f).mp h i iq j jq e
    unfold D delta at this
    split at this <;> split <;> split <;> omega
  have upper (z : Nat) (hi : ∀ i, i<q → a i≤z) : J.max nz ≤ z := by
    have mem := List.max_mem nz
    simp only [J,List.mem_cons,List.mem_map,List.mem_range] at mem
    rcases mem with e | ⟨i,iq,e⟩
    · change J.max nz = 0 at e; omega
    exact e ▸ hi i iq
  refine ⟨J.max nz,upper _ ?_,?_⟩
  · intro i iq; unfold a bot stamp; split <;> omega
  intro i iq
  have lo : a i ≤ J.max nz := List.le_max_of_mem
    (show a i ∈ J by simp only [J,List.mem_cons,List.mem_map,List.mem_range];exact Or.inr ⟨i,iq,rfl⟩)
  have hi := upper (b i) (fun j jq => ab j i jq iq)
  have := valid S (f i)
  unfold Valid at this
  unfold a bot at lo
  unfold b top at hi
  rw [floor_iff]
  split at lo <;> split at hi <;> omega

def assigned (g : Nat → Nat) (a : Nat) :=
  (List.range q).filter (fun i => decide (g i=a))

theorem mem (g : Nat → Nat) (a i : Nat) : i ∈ assigned q g a ↔ i<q ∧ g i=a := by
  simp [assigned]

theorem nd (g : Nat → Nat) (a : Nat) : (assigned q g a).Nodup :=
  List.nodup_range.sublist (List.filter_sublist)

def Allocation (u : Nat) (g : Nat → Nat) : Prop :=
  u ≤ 2*q ∧ (∀ i, i<q → g i ≤ S.arms) ∧
  (∀ i, i<q → g i=0 → u=2*stamp q i) ∧
  (∀ i, i<q → ∀ j, j<q → g i=0 → g j=0 → i=j) ∧
  ∀ a, 0<a → a≤S.arms → Required u (stamp q) (assigned q g a) ≤ S.len a

theorem forward {f : Nat → Point S} (w : Witness (D S) q f) :
    ∃ u g, Allocation S q u g := by
  obtain ⟨u,lim,bounds⟩ := cut S q w
  let g := fun i => A S (f i)
  refine ⟨u,g,lim,fun i _ => (valid S _).1,fun i iq => (bounds i iq).1,?_,?_⟩
  · intro i iq j jq a b
    by_cases e : i=j
    · exact e
    have h := (allPairs S q f).mp w i iq j jq e
    have vi := valid S (f i)
    have vj := valid S (f j)
    unfold Valid at vi vj
    unfold g at a b
    unfold D delta at h
    split at h <;> omega
  intro a pos bd
  apply (feasible u (stamp q) _ _ (mono q) (nd q g a)).mp
  refine ⟨fun i => X S (f i),?_,?_⟩
  · intro i hi
    obtain ⟨iq,e⟩ := (mem q g a i).mp hi
    unfold g at e; subst a
    have := valid S (f i)
    unfold Valid at this
    exact ⟨(bounds i iq).2 pos,show X S (f i) ≤ S.len (A S (f i)) by omega⟩
  intro i hi j hj ne
  obtain ⟨iq,e⟩ := (mem q g a i).mp hi
  obtain ⟨jq,r⟩ := (mem q g a j).mp hj
  have := (allPairs S q f).mp w i iq j jq ne
  unfold g at e r
  rw [D,ite_eq_left (e.trans r.symm)] at this
  exact this

theorem backward {u : Nat} {g : Nat → Nat} (a : Allocation S q u g) :
    Attains (D S) q := by
  obtain ⟨lim,bound,eq,uniq,fit⟩ := a
  have each (z : Nat) : ∃ d, 0<z → z≤S.arms → Layout u (stamp q) (assigned q g z) (S.len z) d := by
    by_cases ok : 0<z ∧ z≤S.arms
    · obtain ⟨d,h⟩ := (feasible u (stamp q) _ _ (mono q) (nd q g z)).mpr (fit z ok.1 ok.2)
      exact ⟨d,fun _ _ => h⟩
    exact ⟨fun _ => 0,fun p b => False.elim (ok ⟨p,b⟩)⟩
  let d := fun z => Classical.choose (each z)
  let x := fun i => if g i=0 then 0 else d (g i) i
  have dx (i : Nat) (iq : i<q) (pos : 0<g i) :
      floorAt u (stamp q i) ≤ x i ∧ x i ≤ S.len (g i) := by
    unfold x; rw [ite_eq_right (by omega)]
    exact (Classical.choose_spec (each (g i)) pos (bound i iq)).1 i
      ((mem q _ _ _).mpr ⟨iq,rfl⟩)
  have val (i : Nat) (iq : i<q) : Valid S (g i) (x i) := by
    refine ⟨bound i iq,?_⟩
    by_cases z : g i=0
    · exact Or.inl ⟨z,by simp [x,z]⟩
    have h := dx i iq (by omega)
    have := (floor_iff _ _ _).mp h.1
    exact Or.inr ⟨by omega,by omega,h.2⟩
  let f := fun i => if h : i<q then (⟨(g i,x i),val i h⟩ : Point S) else center S
  have formulas (i : Nat) (iq : i<q) : A S (f i)=g i ∧ X S (f i)=x i := by
    simp [f,iq,A,X]
  refine ⟨f,(allPairs S q f).mpr ?_⟩
  intro i iq j jq ne
  rw [D,(formulas i iq).1,(formulas j jq).1,(formulas i iq).2,(formulas j jq).2]
  split
  · next same =>
    have pos : 0<g i := by
      by_cases z : g i=0
      · exact False.elim (ne (uniq i iq j jq z (same.symm.trans z)))
      omega
    have h := (Classical.choose_spec (each (g i)) pos (bound i iq)).2 i
      ((mem q _ _ _).mpr ⟨iq,rfl⟩) j ((mem q _ _ _).mpr ⟨jq,same.symm⟩) ne
    unfold x
    rw [ite_eq_right (show g i≠0 by omega),ite_eq_right (show g j≠0 by omega),←same]
    exact h
  · next diff =>
    have cone (l : Nat) (lq : l<q) :
        (g l=0 ∧ u=2*stamp q l) ∨
        (0<g l ∧ 2*stamp q l+1 ≤ u+2*x l ∧ u+1 ≤ 2*stamp q l+2*x l) := by
      by_cases z : g l=0
      · exact Or.inl ⟨z,eq l lq z⟩
      exact Or.inr ⟨by omega,(floor_iff _ _ _).mp (dx l lq (by omega)).1⟩
    have := cone i iq
    have := cone j jq
    unfold delta; omega

theorem decision : (∃ f, Plays (Near S) q f) ↔ ∃ u g, Allocation S q u g := by
  simp only [plays_iff (metric S)]
  constructor
  · rintro ⟨f,w⟩; exact forward S q w
  rintro ⟨u,g,a⟩; exact backward S q a

#print axioms decision
end Cooling65

