import Std
namespace Boyles.Lift

-- The radius 4 comes from squaring the quiet equation twice.
-- A cube root of unity modulo 3^(j+2), lifted by repeated cubing.
theorem residue (j : Nat) :
    ∃ u : Nat, 4^(3^j)=1+3^(j+1)*u ∧ u%3=1 := by
  induction j with
  | zero => exact ⟨1,rfl,rfl⟩
  | succ j ih =>
    obtain ⟨u,h,e⟩ := ih
    let a := 3^j*u
    have t : 4^(3^j)=1+3*a := by rw [h,Nat.pow_succ];unfold a;ac_rfl
    refine ⟨u*(1+3*a+3*a*a),?_,?_⟩
    · rw [Nat.pow_succ 3 j,Nat.pow_mul,t]
      rw [Nat.pow_succ 3 (j+1),Nat.pow_succ 3 j]
      unfold a
      grind
    simp [Nat.mul_mod,Nat.add_mod,e]

theorem lifts (j : Nat) :
    ∃ u v : Nat,
      4^(3^j)=1+3^(j+1)+3^(j+2)*u ∧
      4^(2*3^j)=1+2*3^(j+1)+3^(j+2)*v := by
  obtain ⟨a,h,e⟩ := residue j
  obtain ⟨u,rfl⟩ : ∃ u, a=1+3*u := ⟨a/3,by omega⟩
  refine ⟨u,2*u+3^j*(1+3*u)^2,?_,?_⟩
  · rw [h,Nat.pow_succ 3 (j+1)]
    grind
  rw [Nat.mul_comm 2 (3^j),Nat.pow_mul,h,Nat.pow_succ 3 (j+1),Nat.pow_succ 3 j]
  grind

#print axioms lifts
end Boyles.Lift
