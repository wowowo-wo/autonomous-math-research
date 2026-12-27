import R013Dimensions

namespace Sevens

/-- Reserve the first 2×2 corner of the right strip when k is odd.  When its
    width is two, this moves its top row down by one.  With width three,
    only the final column of the first tile is removed. -/
theorem plans (k : ℕ) (hk : 0 < k) :
    ∃ w b l q u v : ℕ, w = 2*u+3*v ∧ (u=0 ∨ b%3=0) ∧ (v=0 ∨ b%2=0) ∧
      (l=2 ∨ l=3) ∧ q+2*(k%2) ≤ b ∧ (b-q-2*(k%2))%(6/l)=0 ∧
      w*b+l*(b-q-2*(k%2))+4*(k%2)=area k ∧ 2*k+1+w+l+b ≤ threshold k := by
  rcases dimensions k hk with ⟨w,b,l,q,u,v,hw,hu,hv,hl,hq,hd,ha,hp⟩ |
    ⟨h,r,ho,hr,ha,hp⟩
  · by_cases he : k%2 = 0
    · refine ⟨w,b,l,q,u,v,hw,hu,hv,hl,by omega,?_,?_,hp⟩
      · simpa [he] using hd
      · rw [he]
        simp only [Nat.mul_zero,Nat.sub_zero,Nat.add_zero]
        unfold area
        omega
    · rcases hl with rfl|rfl
      · change (b-q)%3=0 at hd
        refine ⟨w,b,2,q+1,u,v,hw,hu,hv,Or.inl rfl,by omega,?_,?_,hp⟩
        · change (b-(q+1)-2*(k%2))%3=0
          omega
        · unfold area
          omega
      · change (b-q)%2=0 at hd
        refine ⟨w,b,3,q,u,v,hw,hu,hv,Or.inr rfl,by omega,?_,?_,hp⟩
        · change (b-q-2*(k%2))%2=0
          omega
        · unfold area
          omega
  · have e : (h-2)*h + 2*h = h*h := by
      rw [← Nat.add_mul,Nat.sub_add_cancel (by omega : 2 ≤ h)]
    refine ⟨h-2,h,2,0,0,2*r,by omega,Or.inl rfl,Or.inr (by omega),Or.inl rfl,
      by omega,?_,by omega,by omega⟩
    change (h-0-2*(k%2))%3 = 0
    omega

#print axioms plans
end Sevens
