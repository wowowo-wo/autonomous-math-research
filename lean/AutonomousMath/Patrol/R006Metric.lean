import R006Upper
namespace Four
set_option maxHeartbeats 1000000
theorem unit (p q z : V) (e : step p q) : d p z ≤ d q z + 1 := by
  obtain ⟨i,x⟩ := p
  obtain ⟨j,y⟩ := q
  obtain ⟨k,w⟩ := z
  by_cases a : x=0
  · subst x
    by_cases b : y=0
    · subst y
      simp only [d,ite_true]
      repeat' first | omega | split
    obtain ⟨rfl,u⟩ := edge_core (by omega : 0<y) e
    by_cases t : j=k
    · subst k
      rw [same];simp only [d,ite_true,u];repeat' first | omega | split
    simp only [d,ite_true,Nat.one_ne_zero,t,ite_false]
    repeat' first | omega | split
  by_cases b : y=0
  · subst y
    obtain ⟨rfl,u⟩ := edge_core (by omega : 0<x) (rev e)
    by_cases t : i=k
    · subst k
      rw [same];simp only [d,ite_true,u];repeat' first | omega | split
    have g := small i k
    have g' := disj i k
    simp only [d,ite_true,Nat.one_ne_zero,t,ite_false]
    repeat' first | omega | split
    all_goals grind
  obtain ⟨rfl,_,_⟩ := edge_pos (by omega : 0<x) (by omega : 0<y) e
  simp only [d,a,b,ite_false]
  repeat' first | omega | split

theorem walkDown {r : Nat} (p q : V) (vp : valid r p) (vq : valid r q) (ne : p ≠ q) :
    ∃ z, valid r z ∧ step p z ∧ d z q < d p q := by
  obtain ⟨i,x⟩ := p
  obtain ⟨j,y⟩ := q
  simp only [valid] at vp vq
  by_cases eq : i=j
  · subst j
    have : x ≠ y := fun h => ne (by rw [h])
    refine ⟨(i,if x < y then x+1 else x-1),?_,?_,?_⟩ <;>
      simp only [valid,step,same] <;> split <;> omega
  by_cases a : x=0
  · subst x
    by_cases b : y=0
    · subst y
      exact ⟨(j,0),vq,coreStep _ _,by rw [same];simp [d,eq]⟩
    by_cases h : join i j
    · exact ⟨(j,1),by unfold valid;dsimp;omega,first h,by
        rw [same];simp only [d,ite_true,b,ite_false,h];omega⟩
    exact ⟨(j,0),Nat.zero_le _,coreStep _ _,by rw [same];simp [d,b,h]⟩
  by_cases b : 1<x
  · refine ⟨(i,x-1),by unfold valid;dsimp;omega,along (by omega) (by omega),?_⟩
    simp only [d,a,show x-1≠0 by omega,eq,ite_false]
    split <;> omega
  have ax : x=1 := by omega
  subst x
  by_cases cy : y=0
  · subst y
    by_cases c : join j i
    · exact ⟨(j,0),vq,rev (first c),by rw [same];simp [d,c]⟩
    exact ⟨(i,0),Nat.zero_le _,rev (first (self _)),by simp [d,c,eq]⟩
  by_cases w : gap i j = 0
  · obtain ⟨u,ui,uj⟩ := common i j w
    exact ⟨(u,0),Nat.zero_le _,rev (first ui),by simp [d,cy,uj,eq]; omega⟩
  exact ⟨(i,0),Nat.zero_le _,rev (first (self _)),by simp only [d,cy,eq,Nat.one_ne_zero,ite_true,ite_false];split <;> omega⟩

inductive Walk (r : Nat) : V → V → Nat → Prop where
  | nil (x) : valid r x → Walk r x x 0
  | cons {x y z n} : valid r x → step x y → Walk r y z n → Walk r x z (n+1)

theorem minimal {r p q n} (w : Walk r p q n) : d p q ≤ n := by
  induction w with
  | nil x => obtain ⟨i,x⟩ := x;simp [same]
  | @cons x y z _ _ e _ ih => have := unit x y z e;omega

theorem shortest {r : Nat} (p q : V) (vp : valid r p) (vq : valid r q) :
    Walk r p q (d p q) := by
  by_cases e : p=q
  · subst q;obtain ⟨i,x⟩ := p
    simp only [same,Nat.sub_self,Nat.add_zero]
    exact .nil _ vp
  obtain ⟨z,hz,edge,de⟩ := walkDown p q vp vq e
  have w := shortest z q hz vq
  have u := unit p z q edge
  rw [show d p q = d z q+1 by omega]
  exact .cons vp edge w
termination_by d p q

def Chordal (r : Nat) : Prop := ∀ S : SetV, (∀ x, S x → valid r x) → (∃ x, S x) →
  ∃ v, S v ∧ ∀ a b, S a → S b → step v a → step v b → step a b

theorem chordal (r : Nat) : Chordal r := by
  intro S inside non
  have maximal : ∀ n : Nat, (∀ x, S x → x.2 ≤ n) → ∃ v, S v ∧ ∀ x, S x → x.2 ≤ v.2 := by
    intro n
    induction n with
    | zero =>
      intro h
      obtain ⟨x,hx⟩ := non
      exact ⟨x,hx,fun y hy => Nat.le_trans (h y hy) (Nat.zero_le _)⟩
    | succ n ih =>
      intro h
      by_cases eq : ∃ x, S x ∧ x.2=n+1
      · obtain ⟨x,hx,e⟩ := eq
        exact ⟨x,hx,fun y hy => by rw [e];exact h y hy⟩
      exact ih (fun y hy => Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (h y hy) (fun a => eq ⟨_,hy,a⟩)))
  obtain ⟨⟨i,h⟩,hv,g⟩ := maximal (2*r+1) inside
  refine ⟨_,hv,?_⟩
  rintro ⟨j,x⟩ ⟨k,y⟩ ha hb a b
  have c : x ≤ h := g _ ha
  have w : y ≤ h := g _ hb
  by_cases u : x=0
  · subst x
    by_cases v : y=0
    · subst y; exact coreStep _ _
    obtain ⟨rfl,hj⟩ := edge_core (by omega : 0<h) (rev a)
    obtain ⟨rfl,_,_⟩ := edge_pos (by omega : 0<1) (by omega : 0<y) b
    rw [show y=1 by omega]
    exact first hj
  by_cases v : y=0
  · subst y
    obtain ⟨rfl,hk⟩ := edge_core (by omega : 0<h) (rev b)
    obtain ⟨rfl,_,_⟩ := edge_pos (by omega : 0<1) (by omega : 0<x) a
    rw [show x=1 by omega]
    exact rev (first hk)
  obtain ⟨rfl,_,_⟩ := edge_pos (by omega : 0<h) (by omega : 0<x) a
  obtain ⟨rfl,_,_⟩ := edge_pos (by omega : 0<h) (by omega : 0<y) b
  exact along (by omega) (by omega)

end Four
