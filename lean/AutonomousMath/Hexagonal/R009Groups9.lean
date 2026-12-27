import R009Side9
namespace Hex.Bands
open Tree

structure Middle (L : List V) (n : Nat) : Prop where
  total : L.countP high + L.countP low ≤ 10*n
  ends : L.countP (onRow 0) + L.countP (onRow 8) ≤ 2*n
  empty : n=0 → L=[]
  width : n=1 → Span L 1

def Hub (L : List V) (n : Nat) := Middle L n ∧ Middle (rev L) n

theorem singleMid {a b : Tree} (v : Valid (merge a b)) (ra : a.root.2=4) (rb : b.root.2=4) :
    Middle (merge a b).cells 1 := by
  obtain ⟨h,k⟩ := central v.1 (by have := v.2.1;omega) ra rb
  refine ⟨h,k,by simp,?_⟩
  intro _
  have w : Valid (merge (spin a) (spin b)) := rotate v
  have f := spanRev (bandSpan w (by simp [rot,ra]) (by simp [rot,rb]))
  change Span (rev (spin (merge a b)).cells) 1 at f
  rw [orient,twiceL] at f
  exact f

theorem choose {t : Tree} (v : Valid t) : Facing t ∨ Facing (spin t) ∨ Hub t.cells 1 := by
  obtain ⟨a,b,rfl,_,_,ad,_⟩ := splitLarge v.1 (by have := v.2.1;omega)
  have r := (beside ad (show near b.root b.root 0 by simp [near])).2.1
  by_cases e : a.root.2 < 4 ∨ b.root.2 < 4
  · exact .inl (front v (by omega) (by omega) e)
  have w : Valid (merge (spin a) (spin b)) := rotate v
  by_cases h : 4 < a.root.2 ∨ 4 < b.root.2
  · exact .inr (.inl (front w (by simp [rot];omega) (by simp [rot];omega) (by simp [rot];omega)))
  refine .inr (.inr ⟨singleMid v (by omega) (by omega),?_⟩)
  rw [← orient]
  exact singleMid w (by simp [rot];omega) (by simp [rot];omega)

theorem addMiddle {A B : List V} {n : Nat} (a : Middle A 1) (b : Middle B n) :
    Middle (A++B) (n+1) := by
  rcases a with ⟨u,v,_,w⟩
  rcases b with ⟨x,y,z,_⟩
  constructor
  · simp only [List.countP_append];omega
  · simp only [List.countP_append];omega
  · intro e;omega
  intro e
  rw [z (by omega),List.append_nil]
  exact w rfl

theorem moveFront (A B C : List V) : (B ++ (A ++ C)).Perm (A ++ (B ++ C)) := by
  rw [← List.append_assoc,← List.append_assoc]
  exact List.perm_append_comm.append_right _

theorem groups (ts : List Tree) (valid : ∀ t ∈ ts, Valid t) :
    ∃ L R C u v c, Side L u ∧ Side R v ∧ Hub C c ∧
    u.n+v.n+c=ts.length ∧ (L ++ (rev R ++ C)).Perm (support ts) := by
  induction ts with
  | nil =>
    have h : Middle [] 0 := ⟨by decide,by decide,by simp,by simp⟩
    exact ⟨[],[],[],zero,zero,0,blank,blank,⟨h,h⟩,rfl,List.Perm.refl _⟩
  | cons t ts ih =>
    obtain ⟨L,R,C,u,v,c,a,b,d,n,p⟩ := ih (fun s h => valid s (List.mem_cons_of_mem _ h))
    have q := p.append_left t.cells
    rw [List.length_cons]
    rcases choose (valid t (by simp)) with f|f|f
    · obtain ⟨x,k,y⟩ := face f a
      refine ⟨_,_,_,_,_,_,k,b,d,by omega,?_⟩
      rw [List.append_assoc]
      exact q
    · obtain ⟨x,k,y⟩ := face f b
      refine ⟨_,_,_,_,_,_,a,k,d,by omega,?_⟩
      rw [app,orient,twiceL,List.append_assoc]
      exact (moveFront _ _ _).trans q
    have hub : Hub (t.cells ++ C) (c+1) :=
      ⟨addMiddle f.1 d.1,by rw [app];exact addMiddle f.2 d.2⟩
    refine ⟨_,_,_,_,_,_,a,b,hub,by omega,?_⟩
    exact ((moveFront t.cells (rev R) C).append_left L).trans ((moveFront _ _ _).trans q)
#print axioms groups
end Hex.Bands
