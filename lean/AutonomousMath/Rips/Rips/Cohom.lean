import Rips.Pairing
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Abel

namespace Rips.Lower
noncomputable section
variable {X K : Type} [Field K]

private theorem dadd (f g : List X → K) (l : List X) :
    delta (f + g) l = delta f l + delta g l := by
  induction l generalizing f g with
  | nil => simp [delta]
  | cons x xs ih =>
    rw [delta,delta,delta]
    have e := ih (fun t => f (x::t)) (fun t => g (x::t))
    simp only [Pi.add_def] at e ⊢
    rw [e]
    abel

private theorem dsmul (c : K) (f : List X → K) (l : List X) :
    delta (c • f) l = c * delta f l := by
  induction l generalizing f with
  | nil => simp [delta]
  | cons x xs ih =>
    rw [delta,delta]
    have e := ih (fun t => f (x::t))
    simp only [Pi.smul_def,smul_eq_mul] at e ⊢
    rw [e,mul_sub]

private theorem dzero (l : List X) : delta (0 : List X → K) l = 0 := by
  simpa using dsmul (0 : K) (0 : List X → K) l

variable (K) (q : ℕ) (S : List X → Prop)

def cycles : Submodule K (List X → K) where
  carrier := {f | ∀ l : List X, l.length = q+2 → S l → delta f l = 0}
  zero_mem' := fun l _ _ => dzero l
  add_mem' := by
    intro f g hf hg l hl hs
    rw [dadd,hf l hl hs,hg l hl hs,add_zero]
  smul_mem' := by
    intro c f hf l hl hs
    rw [dsmul,hf l hl hs,mul_zero]

def boundaries : Submodule K (cycles K q S) where
  carrier := {f | ∃ g : List X → K, ∀ l : List X, l.length = q+1 → S l → f.val l = delta g l}
  zero_mem' := ⟨0,fun l _ _ => (dzero l).symm⟩
  add_mem' := by
    rintro f g ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨a+b,fun l hl hs => ?_⟩
    change f.val l + g.val l = _
    rw [dadd,ha l hl hs,hb l hl hs]
  smul_mem' := by
    rintro c f ⟨a,ha⟩
    refine ⟨c • a,fun l hl hs => ?_⟩
    change c * f.val l = _
    rw [dsmul,ha l hl hs]

abbrev Cohom := (cycles K q S) ⧸ (boundaries K q S)

variable {S} {T : List X → Prop}

def restrictCycles (sub : ∀ l, S l → T l) : cycles K q T →ₗ[K] cycles K q S where
  toFun f := ⟨f.val,fun l hl hs => f.property l hl (sub l hs)⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def restrictH (sub : ∀ l, S l → T l) : Cohom K q T →ₗ[K] Cohom K q S :=
  (boundaries K q T).mapQ (boundaries K q S) (restrictCycles K q sub) (by
    rintro f ⟨a,ha⟩
    exact ⟨a,fun l hl hs => ha l hl (sub l hs)⟩)

end
end Rips.Lower
