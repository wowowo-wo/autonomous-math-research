import R013Cover
import R013Realize
import R013Plans
namespace Sevens
theorem fromPlan (k w b l q u v : ℕ)
    (hw : w = 2*u+3*v) (hu : u=0 ∨ b%3=0) (hv : v=0 ∨ b%2=0)
    (hl : l=2 ∨ l=3) (hb : q+2*(k%2) ≤ b) (hd : (b-q-2*(k%2))%(6/l)=0)
    (ha : w*b+l*(b-q-2*(k%2))+4*(k%2)=area k)
    (hs : 2*k+1+w+l+b ≤ threshold k) : feasible (threshold k) k := by
  obtain ⟨n,A,hn⟩ := rectangle 0 0 w b u v hw hu hv
  have other : ∃ m, Fill (box w (↑q+↑(2*(k%2))) l (b-q-2*(k%2))) m ∧
      6*m=l*(b-q-2*(k%2)) := by
    rcases hl with rfl|rfl
    · exact rectangle _ _ _ _ 1 0 (by decide) (Or.inr hd) (Or.inl rfl)
    · exact rectangle _ _ _ _ 0 1 (by decide) (Or.inl rfl) (Or.inr hd)
  obtain ⟨m,B,hm⟩ := other
  obtain ⟨a,S,hS,fit⟩ := assemble w b l q (k%2) n m hl (by omega) hb A B
  unfold area at ha
  rw [show k%2+2*n+2*m = k by omega] at hS
  apply realize hS
  have bound := covers fit hl hb
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one] at bound
  rcases hl with rfl|rfl <;> omega

theorem build (k : ℕ) (hk : 0 < k) : feasible (threshold k) k := by
  obtain ⟨w,b,l,q,u,v,hw,hu,hv,hl,hb,hd,ha,hs⟩ := plans k hk
  exact fromPlan k w b l q u v hw hu hv hl hb hd ha hs
#print axioms build
end Sevens
