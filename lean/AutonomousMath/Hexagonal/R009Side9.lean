import R009Rotate9
namespace Hex.Bands
open Tree
abbrev Pair9 := Int × Tree
def paint (p : Pair9) := p.2.cells
def Plain (L : List V) (n : Nat) :=
  ∃ ps : List Pair9, ps.length=n ∧ (∀ p ∈ ps, Top p.2 p.1) ∧ (ps.flatMap paint).Perm L

def Fringe (L : List V) (d e : Nat) := d ≤ 1 →
  ∃ W : List V, W.length ≤ e ∧ ∃ l : Int, ∀ x ∈ L, x.2=7 →
    x ∈ W ∨ (d=1 ∧ l ≤ x.1 ∧ x.1 ≤ l+6)

structure Side (L : List V) (u : Totals) : Prop where
  bill : Budget u
  own : L.countP high = u.own
  across : L.countP low = u.across
  edge : L.countP (onRow 0) = u.edge
  away : L.countP (onRow 8) = u.away
  plain : u.d=0 → Plain L u.n
  fringe : Fringe L u.d u.leak

def zero : Totals := ⟨0,0,0,0,0,0,0,0⟩
theorem blank : Side [] zero := by
  refine ⟨?_,rfl,rfl,rfl,rfl,fun _ => ⟨[],rfl,by simp,by simp⟩,?_⟩
  · constructor <;> decide
  exact fun _ => ⟨[],by decide,0,by simp⟩

variable {L : List V} {u : Totals}
theorem addTop {t : Tree} {s : Int} (h : Top t s) (k : Side L u) :
    ∃ v, Side (t.cells ++ L) v ∧ v.n=u.n+1 := by
  obtain ⟨x,b⟩ := chargeTop h
  refine ⟨plus (regular t.cells x) u,⟨b.add k.bill,?_,?_,?_,?_,?_,?_⟩,by simp [plus,regular,Nat.add_comm]⟩
  · rw [List.countP_append,k.own];rfl
  · rw [List.countP_append,k.across];rfl
  · rw [List.countP_append,k.edge];rfl
  · rw [List.countP_append,k.away];rfl
  · intro e
    simp [plus,regular] at e
    obtain ⟨ps,n,f,p⟩ := k.plain e
    refine ⟨(s,t)::ps,by simp [n,plus,regular,Nat.add_comm],?_,p.append_left _⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact h
    exact f y hy
  intro e
  simp only [plus,regular,Nat.zero_add] at e ⊢
  obtain ⟨W,len,l,f⟩ := k.fringe e
  refine ⟨t.cells.filter low ++ W,?_,l,?_⟩
  · rw [List.length_append,← List.countP_eq_length_filter]
    omega
  intro y hy r
  rcases List.mem_append.mp hy with a|a
  · exact .inl (List.mem_append_left _ (List.mem_filter.mpr ⟨a,by simp [low,r]⟩))
  exact (f y a r).imp (List.mem_append_right _) id

theorem addD {t : Tree} (h : Budget (slant t.cells)) (w : Span t.cells 7) (k : Side L u) :
    ∃ v, Side (t.cells ++ L) v ∧ v.n=u.n+1 := by
  refine ⟨plus (slant t.cells) u,⟨h.add k.bill,?_,?_,?_,?_,?_,?_⟩,by simp [plus,slant,Nat.add_comm]⟩
  · rw [List.countP_append,k.own];rfl
  · rw [List.countP_append,k.across];rfl
  · rw [List.countP_append,k.edge];rfl
  · rw [List.countP_append,k.away];rfl
  · simp [plus,slant]
  intro e
  simp only [plus,slant,Nat.zero_add] at e ⊢
  obtain ⟨W,len,l,f⟩ := k.fringe (by omega)
  obtain ⟨m,g⟩ := w
  refine ⟨W,len,m,?_⟩
  intro y hy r
  rcases List.mem_append.mp hy with a|a
  · exact .inr ⟨by omega,g _ a r⟩
  rcases f y a r with z|⟨z,_⟩
  · exact .inl z
  omega

def Facing (t : Tree) := (∃ s, Top t s) ∨ (Budget (slant t.cells) ∧ Span t.cells 7)
theorem face {t : Tree} (h : Facing t) (k : Side L u) :
    ∃ v, Side (t.cells ++ L) v ∧ v.n=u.n+1 := by
  rcases h with ⟨s,h⟩|⟨h,w⟩
  · exact addTop h k
  exact addD h w k

theorem front {a b : Tree} (v : Valid (merge a b)) (p : a.root.2 ≤ 4)
    (q : b.root.2 ≤ 4) (e : a.root.2 < 4 ∨ b.root.2 < 4) : Facing (merge a b) := by
  by_cases h : a.root.2 ≤ 3 ∧ b.root.2 ≤ 3
  · exact .inl (towardsTop v h.1 h.2)
  have r := (beside v.1.1.2.2.1 (show near b.root b.root 0 by simp [near])).2.1
  refine .inr ⟨?_,bandSpan v p q⟩
  by_cases ra : a.root.2=3
  · exact chargeD v.1 v.2.1 ra (by omega)
  have rev := swap v.1 v.2.1
  have m := v.2.1
  rw [merge_mass] at m
  have f := chargeD rev (by rw [merge_mass];omega) (by omega) (by omega)
  have eq : slant (merge a b).cells = slant (merge b a).cells := by
    simp only [slant,cells,List.countP_append,Nat.add_comm]
  rw [eq]
  exact f
#print axioms front
end Hex.Bands
