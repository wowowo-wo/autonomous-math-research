import R008General
import R008Attainment
open Cooling63
namespace Cooling64
variable {W : Type} (H : W → W → Prop)

def U (n : Nat) := 3*n/2 + (if n=3 then 1 else 0)

def Pair (n q : Nat) : Prop :=
  ∃ (X : Type) (B : Space X), (∃ N, CoverBound (V:=X) N) ∧
    Shortest B ∧ Value (Near B) n ∧ Value (ProductNear B H) q

theorem ofTree {n q : Nat} (p : TreePair H n q) : Pair H n q := by
  obtain ⟨X,B,finite,geo,_,base,prod⟩ := p
  exact ⟨X,B,finite,geo,base,prod⟩

theorem necessary [Nonempty W] {n q : Nat} (hn : 2 ≤ n) (pair : Pair H n q) :
    n ≤ q ∧ q ≤ U n := by
  classical
  obtain ⟨X,B,_,geo,base,prod⟩ := pair
  obtain ⟨w⟩ := ‹Nonempty W›
  obtain ⟨f,h⟩ := prod.2
  exact ⟨monotone B H geo w base prod,cooling_product B H geo n hn base.1 q f h⟩

theorem fixed (fork : Fork H) {n q : Nat} (hn : 2 ≤ n) :
    Pair H n q ↔ max n 3 ≤ q ∧ q ≤ U n := by
  constructor
  · intro p
    haveI : Nonempty W := by obtain ⟨a,_⟩ := fork; exact ⟨a⟩
    obtain ⟨lo,up⟩ := necessary H hn p
    obtain ⟨X,B,_,geo,base,prod⟩ := p
    obtain ⟨f,_⟩ := base.2
    classical
    have := three B H geo fork (f 0) prod
    omega
  classical
  rintro ⟨lo,up⟩
  by_cases small : q ≤ 4*n/3+1
  · exact ofTree H ((forkRange H fork hn).mpr ⟨lo,small⟩)
  unfold U at up
  have bound : 2*q ≤ 3*n := by split at up <;> omega
  let p : Strip.Params := ⟨q-1,q-n,by omega,by omega,by omega⟩
  have pn : Strip.n p=n := by unfold Strip.n; dsimp [p]; omega
  have pq : p.m+1=q := by dsimp [p]; omega
  refine ⟨Strip.Point p,Strip.graph p,⟨_,Strip.finite p⟩,Strip.geo p,?_,?_⟩
  · rw [← pn]; exact Strip.baseValue p
  rw [← pq]
  exact Strip.productValue p H fork

def Connected : Prop := ∀ P : W → Prop, (∃ x, P x) → (∃ y, ¬P y) →
    ∃ x y, P x ∧ ¬P y ∧ H x y

theorem pathConnected : Connected path4 := by
  rintro P ⟨a,ha⟩ ⟨b,hb⟩
  apply Classical.byContradiction
  intro no
  have along (x y : Fin 4) (adj : path4 x y) : P x ↔ P y := by
    constructor
    · intro h
      exact Classical.byContradiction (fun k => no ⟨x,y,h,k,adj⟩)
    intro h
    exact Classical.byContradiction (fun k => no ⟨y,x,h,k,Or.symm adj⟩)
  have all (v : Fin 4) : P v ↔ P 0 := by
    have e := along 0 1 (by decide)
    have f := along 1 2 (by decide)
    have g := along 2 3 (by decide)
    rcases (show v=0 ∨ v=1 ∨ v=2 ∨ v=3 by omega) with rfl|rfl|rfl|rfl
    · rfl
    · exact e.symm
    · exact f.symm.trans e.symm
    exact g.symm.trans (f.symm.trans e.symm)
  exact hb ((all b).mpr ((all a).mp ha))

theorem edgeConnected : Connected edge := by
  rintro P ⟨x,hx⟩ ⟨y,hy⟩
  exact ⟨x,y,hx,hy,fun eq => hy (eq ▸ hx)⟩

def Possible (connected : Bool) (n q : Nat) :=
  ∃ (Y : Type) (J : Y → Y → Prop), Nonempty Y ∧ (∃ N,CoverBound (V:=Y) N) ∧
    Simple J ∧ (connected = true → Connected J) ∧ Pair J n q

theorem generalRange (connected : Bool) {n q : Nat} (hn : 2 ≤ n) :
    Possible connected n q ↔ n ≤ q ∧ q ≤ U n := by
  constructor
  · rintro ⟨Y,J,ne,_,_,_,pair⟩
    exact necessary J hn pair
  rintro ⟨lo,hi⟩
  by_cases big : 3≤q
  · exact ⟨Fin 4,path4,inferInstance,⟨4,Fin.val,fun i => i.isLt,fun _ _ => Fin.ext⟩,
      ⟨by decide,by decide⟩,fun _ => pathConnected,
      (fixed path4 pathFork hn).mpr ⟨by omega,hi⟩⟩
  have : n=2 := by omega
  have : q=2 := by omega
  subst n; subst q
  exact ⟨Fin 2,edge,inferInstance,⟨2,Fin.val,fun i => i.isLt,fun _ _ => Fin.ext⟩,
    ⟨by decide,by decide⟩,fun _ => edgeConnected,ofTree _ twoPair⟩

theorem topIncrement (connected : Bool) {n : Nat} (hn : 2 ≤ n) :
    (∀ k, k ≤ n/2+1 → Possible connected n (n+k)) ↔ n=3 := by
  simp only [generalRange connected hn,U]
  constructor
  · intro h
    have := h (n/2+1) (by omega)
    split at this <;> omega
  rintro rfl k hk
  simp; omega

#print axioms fixed
#print axioms generalRange
#print axioms topIncrement
end Cooling64
