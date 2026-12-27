import R013Sevens
import Mathlib.Tactic.Ring

namespace Sevens

/-- The largest product at fixed sum p = side T lies in [T, T+h). -/
private theorem split_side (T : Nat) (ht : 0 < T) :
    ∃ h c : Nat, c ≤ 1 ∧ side T = 2*h+c ∧ T ≤ h*(h+c) ∧ h*(h+c) < T+h := by
  let p := side T
  have hp : 0 < p := Nat.succ_pos _
  have ht₁ : 4*T ≤ p*p := side_sq ht
  have ht₂ : (p-1)*(p-1) < 4*T := by
    have hiff := @side_le T (p-1) ht
    have hne : ¬ side T ≤ p-1 := by change ¬p ≤ p-1; omega
    omega
  have hi : (p-1)*(p-1) + 2*p = p*p+1 := by
    obtain ⟨x,hx⟩ : ∃ x, p = x+1 := ⟨p-1,by omega⟩
    rw [hx, Nat.add_sub_cancel]
    ring
  obtain ⟨h,c,hc,he⟩ : ∃ h c : Nat, c ≤ 1 ∧ p = 2*h+c := ⟨p/2,p%2,by omega,by omega⟩
  have hprod : p*p = 4*(h*(h+c))+c := by
    rw [he]
    rcases (show c = 0 ∨ c = 1 by omega) with rfl|rfl <;> ring
  exact ⟨h,c,hc,he,by omega,by omega⟩

/-- Full strips of widths 2 and 3, then one final strip with q rows removed. -/
private def strip_shape (T p : Nat) : Prop :=
  ∃ w b l q u v : Nat, w = 2*u+3*v ∧ (u = 0 ∨ b%3 = 0) ∧
    (v = 0 ∨ b%2 = 0) ∧ (l = 2 ∨ l = 3) ∧ q < b ∧
    (b-q)%(6/l) = 0 ∧ w*b+l*(b-q) = T ∧ w+l+b ≤ p

/-- When the rightmost strip has width two, the excess area fixes q exactly. -/
private theorem trim_two (T p a b : Nat)
    (ha : (a%2 = 0 ∧ 2 ≤ a) ∨ (a%2 = 1 ∧ 5 ≤ a ∧ b%2 = 0))
    (hb : b%3 = 0) (hp : a+b ≤ p)
    (hd : T ≤ a*b ∧ a*b < T+2*b ∧ (a*b-T)%6 = 0) : strip_shape T p := by
  obtain ⟨u,v,hw,hv⟩ : ∃ u v : Nat, a-2 = 2*u+3*v ∧ (v = 0 ∨ b%2 = 0) := by
    rcases ha with he|ho
    · exact ⟨(a-2)/2,0,by omega,Or.inl rfl⟩
    · exact ⟨(a-5)/2,1,by omega,Or.inr ho.2.2⟩
  have he : (a-2)*b + 2*b = a*b := by
    rw [← Nat.add_mul,Nat.sub_add_cancel (by omega : 2 ≤ a)]
  refine ⟨a-2,b,2,(a*b-T)/2,u,v,hw,Or.inr hb,hv,Or.inl rfl,by omega,?_,by omega,by omega⟩
  change (b-(a*b-T)/2)%3 = 0
  omega

/-- Odd square of side 3 modulo 6. The right strip has width three. -/
private theorem trim_three (T h : Nat) (hm : T%6 = 0) (hr : h%6 = 3)
    (hl : T ≤ h*h) (hu : h*h < T+h) : strip_shape T (2*h+0) := by
  have hmod : (h*h)%6 = 3 := by rw [Nat.mul_mod,hr]
  have he : (h-3)*h + 3*h = h*h := by
    rw [← Nat.add_mul,Nat.sub_add_cancel (by omega : 3 ≤ h)]
  refine ⟨h-3,h,3,(h*h-T)/3,(h-3)/2,0,by omega,Or.inr (by omega),Or.inl rfl,
    Or.inr rfl,by omega,?_,by omega,by omega⟩
  change (h-(h*h-T)/3)%2 = 0
  omega

set_option maxHeartbeats 2000000 in
private theorem make_strips (T h c : Nat) (ht : 0 < T) (hm : T%6 = 0)
    (hc : c ≤ 1) (hl : T ≤ h*(h+c)) (hu : h*(h+c) < T+h) :
    strip_shape T (2*h+c) := by
  have hh : 2 ≤ h := by
    by_contra hn
    have hsmall : h*(h+c) ≤ 1*2 := Nat.mul_le_mul (by omega) (by omega)
    omega
  obtain ⟨z,r,hr,rfl⟩ : ∃ z r : Nat, r ≤ 5 ∧ h = 6*z+r := ⟨h/6,h%6,by omega,by omega⟩
  rcases (show c = 0 ∨ c = 1 by omega) with rfl|rfl
  · rcases (show r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
    · apply trim_two T _ (6*z+0) (6*z+0) <;> ring_nf at hl hu ⊢ <;> omega
    · apply trim_two T _ (6*z+2) (6*z+0) <;> ring_nf at hl hu ⊢ <;> omega
    · apply trim_two T _ (6*z+4) (6*z+0) <;> ring_nf at hl hu ⊢ <;> omega
    · exact trim_three T (6*z+3) hm (by omega) hl hu
    · apply trim_two T _ (6*z+2) (6*z+6) <;> ring_nf at hl hu ⊢ <;> omega
    · apply trim_two T _ (6*z+4) (6*z+6) <;> ring_nf at hl hu ⊢ <;> omega
  · rcases (show r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
    · apply trim_two T _ (6*z+1) (6*z+0) <;> ring_nf at hl hu ⊢ <;> omega
    · apply trim_two T _ (6*z+0) (6*z+3) <;> ring_nf at hl hu ⊢ <;> omega
    · apply trim_two T _ (6*z+2) (6*z+3) <;> ring_nf at hl hu ⊢ <;> omega
    · apply trim_two T _ (6*z+4) (6*z+3) <;> ring_nf at hl hu ⊢ <;> omega
    · apply trim_two T _ (6*z+6) (6*z+3) <;> ring_nf at hl hu ⊢ <;> omega
    · apply trim_two T _ (6*z+5) (6*z+6) <;> ring_nf at hl hu ⊢ <;> omega

private theorem product_residue (h c : Nat) (hc : c ≤ 1) :
    (h*(h+c))%6 ≠ 5 ∧ ((h*(h+c))%6 = 4 → c = 0 ∧ (h%6 = 2 ∨ h%6 = 4)) := by
  have test : ∀ i : Fin 6, ∀ j : Fin 2,
      (i.val*((i.val+j.val)%6))%6 ≠ 5 ∧
      ((i.val*((i.val+j.val)%6))%6 = 4 → j.val = 0 ∧ (i.val = 2 ∨ i.val = 4)) := by
    decide
  rw [Nat.mul_mod h (h+c), Nat.add_mod h c, Nat.mod_eq_of_lt (show c < 6 by omega)]
  exact test ⟨h%6,by omega⟩ ⟨c,by omega⟩

/-- Either the full six-cell tiles fit the budget, or one corner needs a square. -/
private theorem rounding (k : Nat) (hk : 0 < k) :
    2*k+1+side (6*((k+1)/2)) ≤ threshold k ∨
      (∃ h r : Nat, k%2 = 1 ∧ h = 6*r+2 ∧ area k = h*h ∧ 2*k+1+2*h ≤ threshold k) := by
  let T := 6*((k+1)/2)
  have ht : 0 < T := by unfold T; omega
  have ha : 0 < area k := by unfold area; omega
  have htA : T = area k + 2*(k%2) := by unfold area T; omega
  have hb : 2*k+1+side (area k) ≤ threshold k := by unfold threshold; omega
  obtain ⟨h,c,hc,hp,hl,_⟩ := split_side (area k) ha
  by_cases he : T ≤ h*(h+c)
  · left
    have hs : side T ≤ side (area k) := by
      apply (side_le ht).mpr
      rw [hp]
      have e : (2*h+c)*(2*h+c) = 4*(h*(h+c))+c*c := by ring
      omega
    exact Nat.le_trans (Nat.add_le_add_left hs _) hb
  have hodd : k%2 = 1 := by omega
  have ha4 : area k % 6 = 4 := by unfold area; omega
  obtain ⟨hne,h4⟩ := product_residue h c hc
  have heq : area k = h*(h+c) := by omega
  obtain ⟨rfl,hr⟩ := h4 (by omega)
  have hsq : area k = h*h := heq
  rcases hr with hr|hr
  · right
    exact ⟨h,h/6,hodd,by omega,hsq,by omega⟩
  · left
    have ho : obstacle k := by
      refine ⟨hodd,h/6,?_⟩
      rw [show 6*(h/6)+4 = h by omega]
      unfold area at hsq
      omega
    have hs : side T ≤ side (area k) + 1 := by
      apply (side_le ht).mpr
      rw [hp]
      have e : (2*h+0+1)*(2*h+0+1) = 4*(h*h)+4*h+1 := by ring
      omega
    unfold threshold
    rw [ite_eq_left ho]
    change 2*k+1+side T ≤ 2*k+1+side (area k)+1
    omega

theorem dimensions (k : Nat) (hk : 0 < k) :
    (∃ w b l q u v : Nat, w = 2*u+3*v ∧ (u = 0 ∨ b%3 = 0) ∧
      (v = 0 ∨ b%2 = 0) ∧ (l = 2 ∨ l = 3) ∧ q < b ∧ (b-q)%(6/l) = 0 ∧
      w*b+l*(b-q) = 6*((k+1)/2) ∧ 2*k+1+w+l+b ≤ threshold k) ∨
    (∃ h r : Nat, k%2 = 1 ∧ h = 6*r+2 ∧ area k = h*h ∧ 2*k+1+2*h ≤ threshold k) := by
  rcases rounding k hk with hp|hs
  · left
    let T := 6*((k+1)/2)
    have ht : 0 < T := by unfold T; omega
    have hm : T%6 = 0 := by unfold T; omega
    obtain ⟨h,c,hc,he,hl,hu⟩ := split_side T ht
    obtain ⟨w,b,l,q,u,v,hw,hb,hv,hℓ,hq,hd,ha,hp'⟩ := make_strips T h c ht hm hc hl hu
    change 2*k+1+side T ≤ threshold k at hp
    exact ⟨w,b,l,q,u,v,hw,hb,hv,hℓ,hq,hd,ha,by omega⟩
  · exact Or.inr hs

#print axioms dimensions
end Sevens
