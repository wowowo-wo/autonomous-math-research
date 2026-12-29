import CompletionSets.Pattern

/-! # Signed walks for interval feasibility

An arc carries in order the number of lower bounds used, the signed
cost, the gain in the cycle test and the number of transfer edges.
-/

namespace CompletionSets
noncomputable section
open scoped Classical
variable {X : Type*}

namespace Pattern
open Finset
variable {P : Spec X} {B : Data P} {d e : Table X} {x y z : X}
  {k l n m r s : ℕ} {a b u v : ℝ}

inductive Arc (B : Data P) (d : Table X) (x y : X) : ℕ → ℝ → ℝ → ℕ → Prop
  | up : x ≠ y → P.E x y → Arc B d x y 0 (B.U x y) (P.δ x y) 0
  | lo : x ≠ y → P.E x y → Arc B d x y 1 (-B.L x y) (P.δ x y) 0
  | cap : x ≠ y → ¬P.H x y → Arc B d x y 0 (d x y + P.b x y) (-P.b x y) 1
  | floor : x ≠ y → ¬P.H x y → Arc B d x y 1 (P.b x y - d x y) (-P.b x y) 1

inductive Route (B : Data P) (d : Table X) : X → X → ℕ → ℕ → ℝ → ℝ → ℕ → Prop
  | nil (x : X) : Route B d x x 0 0 0 0 0
  | cons {x y z : X} {n : ℕ} {a u : ℝ} {r k m : ℕ} {b v : ℝ} {s : ℕ} : Arc B d x y n a u r → Route B d y z k m b v s →
      Route B d x z (k+1) (n+m) (a+b) (u+v) (r+s)

theorem Arc.ne (h : Arc B d x y n a u r) : x ≠ y := by cases h <;> assumption

theorem Arc.flip (h : Arc B d x y n a u r) (hd : Strict d) : Arc B d y x n a u r := by
  cases h with
  | up ne h => rw [B.us,P.ds]; exact .up ne.symm (P.es _ _ h)
  | lo ne h => rw [B.ls,P.ds]; exact .lo ne.symm (P.es _ _ h)
  | cap ne h =>
    rw [hd.symm,P.bs]
    exact .cap ne.symm (fun e => h (P.hs _ _ e))
  | floor ne h =>
    rw [hd.symm,P.bs]
    exact .floor ne.symm (fun e => h (P.hs _ _ e))

theorem Arc.tag (h : Arc B d x y n a u r) :
    ∃ t, legal P x y t ∧ u = gain P x y t := by
  cases h
  · exact ⟨false,by assumption,rfl⟩
  · exact ⟨false,by assumption,rfl⟩
  · exact ⟨true,by assumption,rfl⟩
  · exact ⟨true,by assumption,rfl⟩

theorem Arc.last (h : Arc B d x y n a u r) (hr : 0 < r) :
    ¬ P.H x y ∧ u = -P.b x y := by
  cases h <;> first | omega | exact ⟨by assumption,rfl⟩

theorem Arc.single (h : Arc B d x y n a u r) : Route B d x y 1 n a u r := by
  simpa only [add_zero] using Route.cons h (.nil y)

theorem Route.append (h : Route B d x y k n a u r) (g : Route B d y z l m b v s) :
    Route B d x z (k+l) (n+m) (a+b) (u+v) (r+s) := by
  induction h with
  | nil => simpa only [zero_add] using g
  | cons edge _ ih =>
    rw [Nat.succ_add,add_assoc,add_assoc,add_assoc,add_assoc]
    exact .cons edge (ih g)

theorem Route.reverse (h : Route B d x y k n a u r) (hd : Strict d) :
    Route B d y x k n a u r := by
  induction h with
  | nil => exact .nil _
  | @cons x y z n a u r k m b v s edge _ ih =>
    simpa only [add_comm m n,add_comm b a,add_comm v u,add_comm s r]
      using ih.append (edge.flip hd).single

theorem Route.zero (h : Route B d x y k n a u r) (hk : k = 0) :
    x = y ∧ n = 0 ∧ a = 0 ∧ u = 0 ∧ r = 0 := by
  cases h
  · simp
  omega

theorem Route.rotate (h : Route B d x y k n a u r) (hr : 0 < r) :
    ∃ p q i j f g w t lm lo lq hq x₁ y₁ z₁ z₂,
    Arc B d p q i f w t ∧ 0 < t ∧
    Route B d x p j lm x₁ y₁ z₁ ∧ Route B d q y g lo lq hq z₂ ∧
    k = j+g+1 ∧ n = lm+lo+i ∧ a = x₁+lq+f ∧ u = y₁+hq+w ∧ r = z₁+z₂+t := by
  induction h with
  | nil => omega
  | @cons x y z n a u r k m b v s edge tail ih =>
    by_cases pos : 0 < r
    · exact ⟨x,y,n,0,a,k,u,r,0,m,b,v,0,0,0,s,edge,pos,.nil _,tail,
        by omega,by omega,by linarith,by linarith,by omega⟩
    obtain ⟨p,q,i,j,f,g,w,t,lm,lo,lq,hq,x₁,y₁,z₁,z₂,e,pt,pre,suf,eq1,eq2,eq3,eq4,eq5⟩ :=
      ih (by omega)
    exact ⟨p,q,i,j+1,f,g,w,t,n+lm,lo,lq,hq,a+x₁,u+y₁,r+z₁,z₂,e,pt,.cons edge pre,suf,
      by omega,by omega,by linarith,by linarith,by omega⟩

end Pattern

end
end CompletionSets
