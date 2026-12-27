import R009Rank5
namespace Hex.Five
open Tree
variable {w : Nat} {l : List Tree} {f : Tree → Cut}
def Sorted (l : List Tree) (f : Tree → Cut) (p : List Tree) :=
  p.Pairwise (fun x y => key l f x ≤ key l f y)

theorem beforeStack (sys : System w l f) (perm : (support l).Perm (HP 5 w))
    (u v : List Tree) (a : Tree) (p : (u ++ a::v).Perm l) (s : Sorted l f (u ++ a::v)) :
    Allowed (support u).length (a.mass,1) := by
  by_cases ma : 31 ≤ a.mass
  case neg => exact .inl (by simp;omega)
  have ha : a ∈ l := p.mem_iff.mp (by simp)
  have nd := p.nodup_iff.mpr (uniqueStack sys.nd)
  have g := List.nodup_append.mp nd
  obtain ⟨_,h,i⟩ := List.pairwise_append.mp s
  have k := List.pairwise_cons.mp h
  let c := f a
  have left : (support u).countP c.left = (support u).length := by
    apply List.countP_eq_length.mpr
    intro x hx
    obtain ⟨b,hb,t⟩ := List.mem_flatMap.mp hx
    have b' : b ∈ l := p.mem_iff.mp (List.mem_append_left _ hb)
    have ne := g.2.2 b hb a (by simp)
    rw [show c.left x = c.left b.root from constantColor sys ha b' ma ne x t]
    have e : key l f b ≤ key l f a := i b hb a (by simp)
    cases y : (f a).left b.root with
    | true => rfl
    | false => have := (ordered sys ha b' ma ne).2 y;omega
  have right : (support v).countP c.left = 0 := by
    apply List.countP_eq_zero.mpr
    intro x hx
    obtain ⟨b,hb,t⟩ := List.mem_flatMap.mp hx
    have b' : b ∈ l := p.mem_iff.mp (by simp [hb])
    have ne : b ≠ a := by
      intro eq
      subst b
      exact (List.nodup_cons.mp g.2.1).1 hb
    rw [show c.left x = c.left b.root from constantColor sys ha b' ma ne x t]
    intro e
    have y := (ordered sys ha b' ma ne).1 e
    exact Nat.not_lt_of_ge (k.1 b hb) y
  have own : a.cells.countP c.left = 0 := by
    apply List.countP_eq_zero.mpr
    intro x hx
    rw [show c.left x=false from (sys.valid a ha ma).inside _ hx]
    simp
  have eq := ((perm_support p).trans perm).countP_eq c.left
  rw [show support (u ++ a :: v) = support u ++ (a.cells ++ support v) by
    simp [support,List.flatMap_append],List.countP_append,List.countP_append,left,own,right] at eq
  simp only [Nat.add_zero] at eq
  rw [eq]
  exact (sys.valid a ha ma).allow

def groups (l : List Tree) := l.map (fun t => (t.mass,1))
theorem chain (sys : System w l f) (perm : (support l).Perm (HP 5 w))
    (u v : List Tree) (p : (u ++ v).Perm l) (s : Sorted l f (u ++ v)) :
    Order5 (support u).length (groups v) := by
  induction v generalizing u with
  | nil => trivial
  | cons a v ih =>
    have e := beforeStack sys perm u v a p s
    have step := ih (u ++ [a]) (by simpa using p) (by simpa using s)
    rw [show support (u ++ [a]) = support u ++ a.cells by simp [support,List.flatMap_append],
      List.length_append] at step
    exact ⟨e,step⟩

theorem weights (p : List Tree) :
    ((groups p).map Prod.fst).sum = (support p).length ∧
    ((groups p).map Prod.snd).sum = p.length := by
  induction p with
  | nil => simp [groups,support]
  | cons a p ih =>
    simp only [groups,List.map_cons,List.sum_cons,support,List.flatMap_cons,List.length_append,
      mass] at ih ⊢
    simp only [List.length_cons];omega

theorem sortedLower (sys : System w l f) (perm : (support l).Perm (HP 5 w)) :
    (w+5)/6 ≤ l.length := by
  let cmp (a b : Tree) := decide (key l f a ≤ key l f b)
  have sort : Sorted l f (l.mergeSort cmp) := by
    have e := List.pairwise_mergeSort (le:=cmp)
      (by intro a b c;simp [cmp];omega) (by intro a b;simp [cmp];omega) l
    simpa [Sorted,cmp] using e
  have p := List.mergeSort_perm l cmp
  have h := chain sys perm [] (l.mergeSort cmp) p sort
  obtain ⟨e,g⟩ := weights (l.mergeSort cmp)
  exact bands5 _ h (e.trans (((perm_support p).trans perm).length_eq.trans (hp_size _ _)))
    (g.trans p.length_eq)

theorem reduction (cuts : LocalCuts) {k : Nat} (a : Attain 5 w k) : (w+5)/6 ≤ k := by
  classical
  obtain ⟨l,play,rfl⟩ := a
  have perm := conserve play
  have e (t : Tree) : ∃ c : Cut, t ∈ l → 31 ≤ t.mass → Correct w t c := by
    by_cases h : t ∈ l ∧ 31 ≤ t.mass
    · obtain ⟨c,q⟩ := cuts w t (valid_stacks (hp_nd _ _) play t h.1) h.2 (member_fits play h.1)
      exact ⟨c,fun _ _ => q⟩
    exact ⟨⟨0,fun _ => false⟩,fun x y => False.elim (h ⟨x,y⟩)⟩
  let f (t : Tree) := Classical.choose (e t)
  exact sortedLower (f:=f) ⟨perm.nodup_iff.mpr (hp_nd _ _),fun _ h => member_fits play h,
    actual play,fun t => Classical.choose_spec (e t)⟩ perm

theorem sufficient (cuts : LocalCuts) (w : Nat) (n : 7 ≤ w) :
    Attain 5 w ((w+5)/6) ∧ ∀ k, Attain 5 w k → (w+5)/6 ≤ k :=
  ⟨upper5 w n,fun _ => reduction cuts⟩
#print axioms sufficient
end Hex.Five
