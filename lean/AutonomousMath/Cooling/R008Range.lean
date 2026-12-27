import R008Product
namespace Cooling63

def Value {V : Type} (E : V → V → Prop) (n : Nat) :=
  AtMost E n ∧ ∃ f, Plays E n f

theorem value_iff {V : Type} {E : V → V → Prop} {d : V → V → Nat}
    (h : MetricOf E d) (n : Nat) : Value E n ↔ Exact d n := by
  simp only [Value,upper_iff h,plays_iff h, Exact, Attains]

structure Simple {W : Type} (H : W → W → Prop) : Prop where
  sym : ∀ a b, H a b → H b a
  irrefl : ∀ a, ¬H a a

def Fork {W : Type} (H : W → W → Prop) :=
  ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ¬H a b ∧ ¬H a c

variable {V W : Type} (G : Space V) [DecidableEq V] (H : W → W → Prop)
    [DecidableEq W] [DecidableRel H]

theorem monotone (geo : Shortest G) (a : W) {n q : Nat}
    (lo : Value (Near G) n) (up : Value (ProductNear G H) q) : n ≤ q := by
  obtain ⟨f,h⟩ := ((value_iff geo n).mp lo).2
  apply ((value_iff (productMetric G H geo) q).mp up).1 n (fun i => (f i,a))
  intro i j ij jn
  have := h i j ij jn
  by_cases e : f i=f j
  · rw [e,G.self] at this
    omega
  simp only [lex,ite_eq_right e]
  exact this

theorem three (geo : Shortest G) (fork : Fork H) {q : Nat} (x : V)
    (up : Value (ProductNear G H) q) : 3 ≤ q := by
  obtain ⟨a,b,c,ab,ac,bc,hab,hac⟩ := fork
  apply ((value_iff (productMetric G H geo) q).mp up).1 3
    (fun i => (x, if i=0 then a else if i=1 then b else c))
  intro i j ij jq
  have : (i=0 ∧ j=1) ∨ (i=0 ∧ j=2) ∨ (i=1 ∧ j=2) := by omega
  rcases this with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp [lex, ab,ac,bc,hab,hac] <;> split <;> omega

def TreePair (n q : Nat) : Prop :=
  ∃ (X : Type) (B : Space X), (∃ N, CoverBound (V:=X) N) ∧
    Shortest B ∧ Tree B ∧ Value (Near B) n ∧ Value (ProductNear B H) q

theorem rangeNecessary [Nonempty W] {n q : Nat} (pair : TreePair H n q) :
    n ≤ q ∧ q ≤ 4*n/3+1 := by
  classical
  obtain ⟨X,B,_,geo,tree,base,prod⟩ := pair
  obtain ⟨a⟩ := ‹Nonempty W›
  obtain ⟨f,w⟩ := prod.2
  exact ⟨monotone B H geo a base prod,cooling_product B H geo tree.tf n base.1 q f w⟩

theorem forkRange (fork : Fork H) {n q : Nat} (hn : 2 ≤ n) :
    TreePair H n q ↔ max n 3 ≤ q ∧ q ≤ 4*n/3+1 := by
  constructor
  · intro pair
    haveI : Nonempty W := by obtain ⟨a,_⟩ := fork; exact ⟨a⟩
    obtain ⟨l,u⟩ := rangeNecessary H pair
    obtain ⟨X,B,_,geo,_,base,prod⟩ := pair
    classical
    obtain ⟨f,_⟩ := base.2
    have := three B H geo fork (f 0) prod
    omega
  rintro ⟨l,u⟩
  obtain ⟨a,b,c,ab,ac,bc,hab,hac⟩ := fork
  let p : Comb.Params := ⟨q-1,q-n,by omega,by omega⟩
  have pn : Comb.n p = n := by unfold Comb.n; dsimp [p]; omega
  have pq : p.m+1=q := by dsimp [p]; omega
  refine ⟨Comb.Point p,Comb.graph p,⟨_,Comb.cover p⟩,Comb.geo p,Comb.tree p,?_,?_⟩
  · rw [← pn]
    exact (value_iff (Comb.geo p) _).mpr (Comb.exactBase p)
  rw [← pq]
  exact (value_iff (productMetric (Comb.graph p) H (Comb.geo p)) _).mpr
    (Comb.exactProduct p H a b c ab ac bc hab hac)

def path4 (a b : Fin 4) := a.val+1=b.val ∨ b.val+1=a.val
def empty3 (_ _ : Fin 3) := False
def edge (a b : Fin 2) := a ≠ b
instance : DecidableRel path4 := by intro a b; unfold path4; infer_instance
instance : DecidableRel empty3 := by intro a b; unfold empty3; infer_instance
instance : DecidableRel edge := by intro a b; unfold edge; infer_instance

theorem pathFork : Fork path4 := ⟨0,2,3,by decide,by decide,by decide,by decide,by decide⟩
theorem emptyFork : Fork empty3 := ⟨0,1,2,by decide,by decide,by decide,by decide,by decide⟩

theorem twoValue {X : Type} {E : X → X → Prop}
    (all : ∀ a b, E a b) (a b : X) (ne : a≠b) : Value E 2 := by
  constructor
  · intro q f w
    by_cases big : 2<q
    · exact False.elim (w.1 1 big ⟨f 0,Or.inl rfl,all _ _⟩)
    omega
  refine ⟨fun i => if i=0 then a else b,?_,?_⟩
  · intro j hj
    have : j=0 := by omega
    subst j; simp [Cold]
  intro _
  simp [Cold,Ne.symm ne]

def K2 : Space (Fin 2) where
  d := fun x y => if x=y then 0 else 1
  self := by decide
  sym := by decide
  sep := by decide
  tri := by decide
  cut := by
    rintro P ⟨x,hx⟩ ⟨y,hy⟩
    exact ⟨x,y,hx,hy,ite_eq_right (by intro e; subst y; contradiction)⟩
  neighbor := by decide

theorem twoPair : TreePair edge 2 2 := by
  refine ⟨Fin 2,K2,⟨2,Fin.val,fun i => i.isLt,fun _ _ => Fin.ext⟩,?_,?_,?_,?_⟩
  · constructor
    · change ∀ x y : Fin 2, (if x=y then 0 else 1 : Nat) = 0 ↔ y=x
      decide
    intro x y k
    exact iff_of_true (by change (if x=y then 0 else 1 : Nat) ≤ k+1; split <;> omega)
      ⟨x,by rw [Space.self]; omega,show (if x=y then 0 else 1 : Nat) ≤ 1 by split <;> omega⟩
  · refine ⟨Fin.val,?_,?_⟩ <;> decide
  · exact twoValue (by unfold Near; decide) 0 1 (by decide)
  exact twoValue (by rintro ⟨x,a⟩ ⟨y,b⟩; simp [ProductNear,K2,edge]; grind) (0,0) (1,0) (by decide)

def Family (n q : Nat) :=
  ∃ (Y : Type) (J : Y → Y → Prop), Nonempty Y ∧ (∃ N,CoverBound (V:=Y) N) ∧
    Simple J ∧ TreePair J n q

theorem treeRange {n q : Nat} (hn : 2 ≤ n) :
    Family n q ↔ n ≤ q ∧ q ≤ 4*n/3+1 := by
  constructor
  · rintro ⟨Y,J,ne,_,_,pair⟩
    classical
    exact rangeNecessary J pair
  rintro ⟨lo,hi⟩
  by_cases big : 3≤q
  · refine ⟨Fin 4,path4,inferInstance,⟨4,Fin.val,fun i => i.isLt,fun _ _ => Fin.ext⟩,
      ⟨by decide,by decide⟩,(forkRange path4 pathFork hn).mpr ⟨by omega,hi⟩⟩
  have : n=2 := by omega
  have : q=2 := by omega
  subst n; subst q
  exact ⟨Fin 2,edge,inferInstance,⟨2,Fin.val,fun i => i.isLt,fun _ _ => Fin.ext⟩,
    ⟨by decide,by decide⟩,twoPair⟩

#print axioms treeRange
#print axioms forkRange
end Cooling63
