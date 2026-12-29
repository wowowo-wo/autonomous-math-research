import LevelTrees.Splice
import LevelTrees.Closure

/-! # Distances between old vertices survive a substitution -/

namespace LevelTrees
open Finset
open scoped Classical
noncomputable section
variable {V E U J : Type} [Fintype J] {H D : ℝ} {B h : ℕ}
  (N : Net V E) (e : E) (A : Device U J H D B h)

namespace Net
variable (he : N.w e = H)

theorem restrict_base {g : V ⊕ U → ℝ}
    (hg : ∀ i, |g ((N.splice e A he).l i) - g ((N.splice e A he).r i)| ≤ (N.splice e A he).w i)
    (i : E) : |g (.inl (N.l i)) - g (.inl (N.r i))| ≤ N.w i := by
  by_cases h : i = e
  · subst i
    have h := A.N.le_full (f := fun x => g (N.plug e x)) (fun j => hg (.inr j)) (L U) (R U)
    rw [A.length] at h
    rw [he]
    exact h
  exact hg (.inl ⟨i,h⟩)

theorem extend {f : V → ℝ} (hf : |f (N.l e) - f (N.r e)| ≤ N.w e)
    (he : N.w e = H) :
    ∃ g : V ⊕ U → ℝ, (∀ x, g (.inl x) = f x) ∧ A.N.Lip (fun x => g (N.plug e x)) := by
  obtain ⟨t,ht,t0,t1⟩ := A.height
  have hp : 0 < H := he ▸ N.pos e
  let a := (f (N.r e) - f (N.l e)) / H
  have ha : |a| ≤ 1 := by
    rw [show a = (f (N.r e) - f (N.l e)) / H from rfl, abs_div, abs_of_pos hp, abs_sub_comm]
    exact (div_le_one hp).mpr (hf.trans_eq he)
  let G := fun x => f (N.l e) + a * t x
  let g := Sum.elim f (fun u => G (.inl u))
  have eq : (fun x => g (N.plug e x)) = G := by
    funext x
    rcases x with x|(_|_)
    · rfl
    · simp [g,plug,G,show t (.inr false) = 0 from t0]
    · change f (N.r e) = f (N.l e) + a * t (R U)
      rw [t1,show a = (f (N.r e) - f (N.l e)) / H from rfl,div_mul_cancel₀ _ hp.ne']
      ring

  have bound (x y : U ⊕ Bool) : |G x - G y| ≤ |t x - t y| := by
    dsimp only [G]
    rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) ha
  refine ⟨g,fun _ => rfl,?_⟩
  rw [eq]
  exact ⟨fun j => (bound _ _).trans (ht.1 j),fun _ _ _ h => (bound _ _).trans (ht.2 h)⟩

variable [Fintype E]

theorem full_old (x y : V) :
    (N.splice e A he).full (.inl x) (.inl y) = N.full x y := by
  let M := N.splice e A he
  apply le_antisymm
  · have h := N.le_full (f := fun z => M.full (.inl x) (.inl z))
      (N.restrict_base e A he (M.full_lip (.inl x))) x y
    rwa [M.full_diag,zero_sub,abs_neg,abs_of_nonneg (M.full_nn _ _)] at h
  · obtain ⟨g,base,dev⟩ := N.extend e A (N.full_lip x e) he
    have H : ∀ i, |g (M.l i) - g (M.r i)| ≤ M.w i := by
      rintro (i|j)
      · change |g (.inl (N.l i)) - g (.inl (N.r i))| ≤ N.w i
        rw [base,base]
        exact N.full_lip x _
      · exact dev.1 j
    have h := M.le_full H (.inl x) (.inl y)
    rwa [base,base,N.full_diag,zero_sub,abs_neg,abs_of_nonneg (N.full_nn _ _)] at h

theorem cheap_old (x y : V) :
    (N.splice e A he).cheap (.inl x) (.inl y) = N.cheap x y := by
  let M := N.splice e A he
  apply le_antisymm
  · apply M.cheap_le
    intro g hg
    exact N.le_cheap (f := fun z => g (.inl z))
      ⟨N.restrict_base e A he hg.1,fun u v _ h => hg.2 (.inl ⟨u,v,h,rfl,rfl⟩)⟩ x y
  · apply N.cheap_le
    intro f hf
    obtain ⟨g,base,dev⟩ := N.extend e A (hf.1 e) he
    have hg : M.Lip g := by
      constructor
      · rintro (i|j)
        · change |g (.inl (N.l i)) - g (.inl (N.r i))| ≤ N.w i
          rw [base,base]
          exact hf.1 _
        · exact dev.1 j
      · rintro _ _ _ (⟨u,v,hx,rfl,rfl⟩|⟨u,v,hx,rfl,rfl⟩)
        · rw [base,base]
          exact hf.2 hx
        · exact dev.2 hx
    rw [← base x, ← base y]
    exact M.le_cheap hg _ _

end Net

end
end LevelTrees
