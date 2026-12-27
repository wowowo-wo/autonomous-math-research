import Bases
namespace Hex

theorem upper5 (n : Nat) (hn : 7 ≤ n) : Attain 5 n ((n+5)/6) := by
  by_cases large : 19 ≤ n
  · have t := combine base5_12 (upper5 (n-12) (by omega))
    rwa [show 12+(n-12)=n by omega,show 2+(n-12+5)/6=(n+5)/6 by omega] at t
  have small : n=7 ∨ n=8 ∨ n=9 ∨ n=10 ∨ n=11 ∨ n=12 ∨
      n=13 ∨ n=14 ∨ n=15 ∨ n=16 ∨ n=17 ∨ n=18 := by omega
  rcases small with h|h|h|h|h|h|h|h|h|h|h|h <;> subst n
  · exact base5_7
  · exact base5_8
  · exact base5_9
  · exact base5_10
  · exact base5_11
  · exact base5_12
  · exact combine base5_5 base5_8
  · exact combine base5_5 base5_9
  · exact combine base5_5 base5_10
  · exact combine base5_5 base5_11
  · exact combine base5_5 base5_12
  · exact base5_18
termination_by n

theorem upper9 : Attain 9 32 10 := combine base9_16 base9_16

theorem basic_lower {h w k} (a : Attain h w k) : w*h ≤ 32*k := by
  obtain ⟨t,e,rfl⟩ := a
  rw [← hp_size]
  exact bound (hp_nd _ _) e

theorem member_fits {h w t} (p : Play (HP h w) t) {a} (ha : a ∈ t) :
    ∀ z ∈ a.cells, Fits w h z :=
  fun _ hz => hp_mem ((conserve p).mem_iff.mp (List.mem_flatMap.mpr ⟨a,ha,hz⟩))

theorem lower9structure {k} (a : Attain 9 32 k) (v : k ≤ 9) :
    k = 9 ∧ ∃ t, Play (HP 9 32) t ∧ t.length = 9 ∧
      ∀ s ∈ t, ∃ l r, s = Tree.merge l r ∧ l.Built ∧ r.Built ∧ Adj l.root r.root ∧
        l.mass = 16 ∧ r.mass = 16 ∧ l.degree = 4 ∧ r.degree = 4 ∧
        Interior 32 9 l.root ∧ Interior 32 9 r.root := by
  obtain ⟨t,e,rfl⟩ := a
  obtain ⟨m,n⟩ := nine (hp_nd _ _) (by rw [hp_size]) e v
  refine ⟨m,t,e,m,?_⟩
  intro s hs
  have H := valid_stacks (hp_nd _ _) e _ hs
  have big := (n _ hs).1
  obtain ⟨l,r,eq,hl,hr,j,ml,_,_,u,w,c⟩ :=
    centers H (by omega) (member_fits e hs)
  have sz : s.mass = r.mass + l.mass := by rw [eq];simp [Tree.mass,Tree.cells]
  exact ⟨_,_,eq,hl,hr,j,ml,by omega,u,w,c⟩

theorem lower5structure {w k} (a : Attain 5 w k) (v : k < (w+5)/6) :
    ∃ t, Play (HP 5 w) t ∧ t.length = k ∧
      (∃ s ∈ t, 31 ≤ s.mass) ∧
      ∀ s ∈ t, 31 ≤ s.mass → ∃ l r, s = Tree.merge l r ∧
       l.root.2 = 2 ∧ r.root.2 = 2 ∧ (l.root.1 = r.root.1+1 ∨ r.root.1=l.root.1+1) := by
  obtain ⟨t,e,rfl⟩ := a
  refine ⟨t,e,rfl,?_,fun s hs big =>
    width_five (valid_stacks (hp_nd _ _) e _ hs) big (member_fits e hs)⟩
  have aux (l : List Tree) (h : ¬ ∃ s ∈ l, 31 ≤ s.mass) : (support l).length ≤ 30*l.length := by
    induction l with
    | nil => simp [support]
    | cons s l ih =>
      have n : s.cells.length < 31 := Nat.lt_of_not_ge (fun q => h ⟨s,by simp,q⟩)
      have x := ih (fun ⟨u,m,q⟩ => h ⟨u,by simp [m],q⟩)
      change (s.cells ++ support l).length ≤ _
      rw [List.length_append,List.length_cons];omega
  apply Classical.byContradiction
  intro bad
  have := aux t bad
  rw [(conserve e).length_eq,hp_size] at this
  omega

#print axioms Hex.upper5
#print axioms Hex.upper9
#print axioms Hex.lower5structure
#print axioms Hex.lower9structure
end Hex
