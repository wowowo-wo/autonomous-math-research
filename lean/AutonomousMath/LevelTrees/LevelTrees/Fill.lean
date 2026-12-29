import LevelTrees.Delta

/-! # Adding pairs with successively smaller labels -/

namespace LevelTrees
open Finset
open scoped Classical
noncomputable section

namespace Fill

def net (H : ℝ) (hp : 0 < H) : Net (Bool ⊕ Bool) (Option Bool) where
  l i := match i with
    | none => L Bool
    | some false => L Bool
    | some true => .inl false
  r i := match i with
    | none => R Bool
    | some a => .inl a
  w i := if i = none then H else H/2
  c i x := match i with
    | none => decide (x = R Bool)
    | some false => x.isLeft
    | some true => decide (x = .inl true)
  extra _ _ _ := False
  pos _ := by split <;> positivity
  basis := by decide
  span := by
    intro g h
    have a : g (L Bool) = g (R Bool) := h none
    have b : g (L Bool) = g (.inl false) := h (some false)
    have c : g (.inl false) = g (.inl true) := h (some true)
    have q (x) : g (L Bool) = g x := by
      rcases x with (_|_)|(_|_)
      · exact b
      · exact b.trans c
      · rfl
      · exact a
    exact fun x y => (q x).symm.trans (q y)
  strict h := h.elim
  extra_pos h := h.elim

def branch (H : ℝ) (hp : 0 < H) : Device Bool (Option Bool) H (H/2) 1 1 where
  N := net H hp
  mate := Bool.not
  rev := Bool.not_not
  linked x := by
    refine ⟨some true,rfl,?_⟩
    cases x
    · exact .inl ⟨rfl,rfl⟩
    · exact .inr ⟨rfl,rfl⟩
  act := {some true}
  many := card_singleton _
  active i hi := by
    obtain rfl := mem_singleton.mp hi
    exact ⟨rfl,false,rfl,rfl⟩
  side i hi := by
    obtain rfl := mem_singleton.mp hi
    rfl

  small i := by
    change (if i = none then H else H/2) ≤ H
    split <;> linarith
  length := (net H hp).full_edge none
  height := by
    let f : Bool ⊕ Bool → ℝ := fun x => if x = R Bool then H else 0
    refine ⟨f,⟨?_,fun _ _ _ h => h.elim⟩,by simp [f,L,R],by simp [f]⟩
    rintro (_|(_|_)) <;> simp [net,L,R,f,abs_of_pos hp] <;> positivity
  rest := [(L Bool,R Bool,H)]
  valid p h := by
    obtain rfl := List.mem_singleton.mp h
    exact .inr ⟨none,rfl⟩
  bound := by simp [bill]
  cover g h := by
    refine ⟨h.2 (L Bool,R Bool,H) (List.mem_singleton_self _),?_⟩
    have e : g (.inl false) = g (.inl true) := h.1 (some true) (mem_singleton_self _)
    rintro (_|_) <;> simp [e]

end Fill

namespace Board

variable {V E : Type} [Fintype V] [Fintype E] (P : Board V E)

theorem pad (a : ℕ) (H : ℝ) (hp : 0 < H) (seen : P.seen 0)
    (mn : ∀ x, H ≤ P.label x) (someEdge : ∃ i ∈ P.act, P.N.w i = H) :
    ∃ (W F : Type) (_ : Fintype W) (_ : Fintype F) (Q : Board W F),
      Q.seen 0 ∧ Fintype.card W = Fintype.card V + 2*a ∧
      P.lower ≤ Q.lower ∧ Q.upper ≤ P.upper + H := by
  induction a generalizing V E H with
  | zero =>
    exact ⟨V,E,inferInstance,inferInstance,P,seen,by simp,le_rfl,le_add_of_nonneg_right hp.le⟩
  | succ a ih =>
    obtain ⟨e,ha,he⟩ := someEdge
    let A := Fill.branch H hp
    let M := P.step e A he ha
    have hp' : 0 < H/2 := by positivity
    have reduced : P.seen (H/2) := fun t h => seen t (hp'.trans h)
    have mn' : ∀ x, H/2 ≤ M.label x := by
      rintro (x|y)
      · exact ((half_le_self hp.le).trans (mn x)).trans_eq (P.step_labels e A he ha x).symm
      · exact (P.step_new e A he ha y).ge
    have old : M.seen 0 := M.all_seen (P.step_seen e A he ha reduced) mn'
    have fresh : ∃ i ∈ M.act, M.N.w i = H/2 :=
      ⟨.inr (some true),right_set.mpr (mem_singleton_self _),rfl⟩

    obtain ⟨W,F,hW,hF,Q,obs,n,lo,up⟩ := ih M (H/2) hp' old mn' fresh
    refine ⟨W,F,hW,hF,Q,obs,?_,?_,?_⟩
    · rw [n,Fintype.card_sum,Fintype.card_bool]
      omega
    · have q : M.lower = P.lower + (1:ℕ) * (H/2) := P.step_lower e A he ha
      rw [q] at lo
      exact (le_add_of_nonneg_right (by positivity)).trans lo
    · have q : M.upper ≤ P.upper + (1:ℕ) * (H/2) := P.step_upper e A he ha
      rw [Nat.cast_one] at q
      linarith

end Board

end
end LevelTrees
