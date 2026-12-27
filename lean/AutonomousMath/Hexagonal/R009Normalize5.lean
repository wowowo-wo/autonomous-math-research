import R009Strip5
namespace Hex.Five
open Tree
def move (i : Int) : Tree → Tree
  | seed p => seed (tr i p)
  | merge a b => merge (move i a) (move i b)
@[simp] theorem moved (i : Int) (a : Tree) : (move i a).cells = a.cells.map (tr i) := by
  induction a <;> simp_all [move,cells]
@[simp] theorem movedRoot (i : Int) (a : Tree) : (move i a).root = tr i a.root := by
  induction a <;> simp_all [move,root]
@[simp] theorem movedMass (i : Int) (a : Tree) : (move i a).mass = a.mass := by simp [mass]
theorem adjTr {a b : V} (i : Int) (h : Adj a b) : Adj (tr i a) (tr i b) := by
  unfold Adj
  rw [show sub (tr i b) (tr i a) = sub b a by apply Prod.ext <;> simp [sub,tr] <;> omega]
  exact h
theorem movedLegal {a : Tree} (i : Int) (h : a.legal) : (move i a).legal := by
  induction a with
  | seed => trivial
  | merge a b ia ib =>
    refine ⟨ia h.1,ib h.2.1,?_,by simpa using h.2.2.2⟩
    rw [movedRoot,movedRoot]
    exact adjTr i h.2.2.1
theorem movedBuilt {a : Tree} (i : Int) (h : a.Built) : (move i a).Built := by
  refine ⟨movedLegal i h.1,?_⟩
  rw [moved]
  have aux (l : List V) (d : l.Nodup) : (l.map (tr i)).Nodup := by
    induction l with
    | nil => simp
    | cons x l ih =>
      obtain ⟨n,j⟩ := List.nodup_cons.mp d
      refine List.nodup_cons.mpr ⟨?_,ih j⟩
      intro f
      obtain ⟨y,hy,e⟩ := List.mem_map.mp f
      have eq : y=x := by simp [tr] at e;exact Prod.ext (by omega) (by omega)
      exact n (eq ▸ hy)
  exact aux _ h.2

def occupied (t : Tree) (x : V) : Bool := decide (x ∈ t.cells)
def Centers (t : Tree) := ∃ a b, t=merge a b ∧
    ((a.root=(5,2) ∧ b.root=(6,2)) ∨ (a.root=(6,2) ∧ b.root=(5,2)))
def Twelve := ∀ t : Tree, t.Built → 31 ≤ t.mass → Centers t →
    (∀ x ∈ t.cells, Fits 12 5 x ∧ 1 ≤ x.1 ∧ x.1 ≤ 10) →
    ∃ p, Window (occupied t) p t.mass

theorem recover (lemma12 : Twelve) : LocalCuts := by
  intro w t g big fit
  obtain ⟨j,span,a,b,e,ay,by',pair⟩ := slab5 g big fit
  have u : a.root ∈ t.cells := by rw [e];exact List.mem_append_right _ a.root_mem
  have v : b.root ∈ t.cells := by rw [e];exact List.mem_append_left _ b.root_mem
  have low : (j+5,2) ∈ t.cells := by
    rcases pair with l|r
    · exact (show a.root=(j+5,2) from Prod.ext l.1 ay) ▸ u
    · exact (show b.root=(j+5,2) from Prod.ext r.2 by') ▸ v
  have high : (j+5+1,2) ∈ t.cells := by
    rcases pair with l|r
    · exact (show b.root=(j+5+1,2) from Prod.ext (by omega) by') ▸ v
    · exact (show a.root=(j+5+1,2) from Prod.ext (by omega) ay) ▸ u
  have leftEnd := (fit _ low).1
  have rightEnd := (fit _ high).2.1
  have centre : Centers (move (-j) t) := by
    rw [e]
    refine ⟨move (-j) a,move (-j) b,rfl,?_⟩
    rw [movedRoot,movedRoot]
    rcases pair with l|r
    · left;constructor <;> apply Prod.ext <;> simp [tr] <;> omega
    · right;constructor <;> apply Prod.ext <;> simp [tr] <;> omega
  have box (x : V) (hx : x ∈ (move (-j) t).cells) :
      Fits 12 5 x ∧ 1 ≤ x.1 ∧ x.1 ≤ 10 := by
    rw [moved] at hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have i := span _ hy
    have k := fit _ hy
    simp [Fits,tr] at k ⊢;omega
  obtain ⟨p,h⟩ := lemma12 _ (movedBuilt (-j) g) (by simpa using big) centre box
  let P := fun x => extend p (tr (-j) x)
  have mem (x : V) : tr (-j) x ∈ (move (-j) t).cells ↔ x ∈ t.cells := by
    rw [moved]
    constructor
    · intro hx
      obtain ⟨y,hy,f⟩ := List.mem_map.mp hx
      have eq : y=x := by simp [tr] at f;exact Prod.ext (by omega) (by omega)
      exact eq ▸ hy
    exact fun hx => List.mem_map.mpr ⟨x,hx,rfl⟩
  have free (x : V) (n : x ∉ t.cells) : occupied (move (-j) t) (tr (-j) x)=false := by
    unfold occupied;rw [decide_eq_false_iff_not,mem];exact n
  have bound (x : V) (r : 0 ≤ x.2 ∧ x.2 < 5) (n : x ∉ t.cells) :
      (P x=true → x.1 ≤ j+5+1) ∧ (P x=false → j+5 ≤ x.1) := by
    have k := outside (x:=tr (-j) x) h r (free x n)
    change (P x=true → -j+x.1 ≤ 6) ∧ (P x=false → 5 ≤ -j+x.1) at k
    exact ⟨fun e => by have := k.1 e;omega,fun e => by have := k.2 e;omega⟩
  refine ⟨⟨j+5,P⟩,low,high,?_,?_,fun x hx n => (bound _ hx.2.2 n).1,
    fun x hx n => (bound _ hx.2.2 n).2,?_,?_⟩
  · rw [e];change a.root.1=j+5 ∨ a.root.1=j+5+1;omega
  · intro x hx
    have m := (mem x).mpr hx
    have f := (box _ m).1
    have z := h.1 _ f (by unfold occupied;exact decide_eq_true m)
    change extend p (tr (-j) x) = false
    unfold extend
    rw [ite_eq_right (by have := f.1;omega),ite_eq_left (by have := f.2.1;omega),z]
  · intro x y fx fy nx ny ad
    exact protect h fx.2.2 fy.2.2 (free _ nx) (free _ ny) (adjTr _ ad)
  change Allowed ((HP 5 w).countP P) (t.mass,1)
  have cmp : totalIn P 0 w % 5 = totalIn P j 12 % 5 := by
    apply resize
    · intro x i k y z
      have n : x ∉ t.cells := by intro hx;have := (fit x hx).1;have := span _ hx;omega
      have r := (bound x ⟨y,z⟩ n).2
      cases a : P x <;> simp [a] at r ⊢ <;> omega
    · intro x i k y z
      have n : x ∉ t.cells := by intro hx;have := (fit x hx).2.1;have := span _ hx;omega
      have r := (bound x ⟨y,z⟩ n).1
      cases a : P x <;> simp [a] at r ⊢ <;> omega
  have c1 : totalIn P 0 w = (HP 5 w).countP P := by
    apply List.countP_congr
    intro x _
    rw [show tr 0 x=x by simp [tr]]
  have c2 : totalIn P j 12 = (HP 5 12).countP p := by
    apply List.countP_congr
    intro x hx
    have fx := hp_mem hx
    change extend p (tr (-j) (tr j x)) = true ↔ _
    rw [show tr (-j) (tr j x)=x by apply Prod.ext <;> simp [tr] <;> omega]
    simp [extend,show ¬ x.1<0 from Int.not_lt.mpr fx.1,show x.1<12 from fx.2.1]
  rw [c1,c2] at cmp
  obtain ⟨r,s⟩ := h.2.2.2
  rw [movedMass] at s
  have := maximum g
  exact .inr (.inr ⟨rfl,by simp;omega,_,r,s,cmp⟩)

theorem widthFive (check : Twelve) (w : Nat) (n : 7 ≤ w) :
    Attain 5 w ((w+5)/6) ∧ ∀ k, Attain 5 w k → (w+5)/6 ≤ k :=
  sufficient (recover check) w n
#print axioms widthFive
end Hex.Five
