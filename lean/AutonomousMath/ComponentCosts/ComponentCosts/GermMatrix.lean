import ComponentCosts.Width
import Mathlib.Order.Filter.FilterProduct

namespace ComponentCosts.Systems

open Filter
variable {ι K : Type} [Field K] {d : ℕ}
noncomputable section

private abbrev Mat (K : Type) (d : ℕ) := Matrix (Fin d) (Fin d) K

private def mat (f : Rep K d) : Mat K d := Matrix.toLinAlgEquiv'.symm f

private def entries (F : Filter ι) (g : Germ F (Rep K d)) : Mat (Germ F K) d :=
  Matrix.of fun j k => Germ.map (fun x => mat x j k) g

private theorem entries_apply (F : Filter ι) (x : ι → Rep K d) (j k : Fin d) :
    entries F (x : Germ F (Rep K d)) j k =
      Germ.coeRingHom F (fun a => mat (x a) j k) := rfl

private def entryHom (F : Filter ι) : Germ F (Rep K d) →+* Mat (Germ F K) d where
  toFun := entries F
  map_one' := by
    change entries F ((fun _ : ι => (1 : Rep K d)) : Germ F (Rep K d)) = 1
    ext j k
    rw [entries_apply]
    by_cases h : j = k <;> simp [mat, Matrix.one_apply, h] <;> rfl
  map_zero' := by
    change entries F ((fun _ : ι => (0 : Rep K d)) : Germ F (Rep K d)) = 0
    ext j k
    rw [entries_apply]
    simp [mat]
    rfl
  map_add' x y := by
    induction x, y using Germ.inductionOn₂ with
    | _ x y =>
      change entries F ((x+y : ι → Rep K d) : Germ F (Rep K d)) = _
      ext j k
      rw [entries_apply,Matrix.add_apply,entries_apply,entries_apply,← map_add]
      apply congrArg (Germ.coeRingHom F)
      ext a
      simp [mat]
  map_mul' x y := by
    induction x, y using Germ.inductionOn₂ with
    | _ x y =>
      change entries F ((x*y : ι → Rep K d) : Germ F (Rep K d)) = _
      ext j k
      rw [entries_apply,Matrix.mul_apply]
      simp only [entries_apply,← map_mul,← map_sum]
      apply congrArg (Germ.coeRingHom F)
      ext a
      simp only [mat,Pi.mul_apply, map_mul, Matrix.mul_apply,Finset.sum_apply]

private theorem entry_bijective (F : Filter ι) :
    Function.Bijective (entryHom F (K := K) (d := d)) := by
  constructor
  · intro x y
    induction x, y using Germ.inductionOn₂ with
    | _ x y =>
      intro eq
      apply Germ.coe_eq.mpr
      have h : ∀ᶠ a in F, ∀ j k, mat (x a) j k = mat (y a) j k :=
        eventually_all.mpr fun j => eventually_all.mpr fun k =>
          Germ.coe_eq.mp (congrArg (fun M => M j k) eq)
      exact h.mono fun a ha => Matrix.toLinAlgEquiv'.symm.injective (Matrix.ext ha)
  · intro M
    have lift (j k : Fin d) : ∃ x : ι → K, (x : Germ F K) = M j k :=
      Germ.inductionOn (M j k) fun x => ⟨x,rfl⟩
    choose a ha using lift
    let x (i : ι) : Rep K d := Matrix.toLinAlgEquiv' (Matrix.of fun j k => a j k i)
    refine ⟨(x : Germ F (Rep K d)),?_⟩
    ext j k
    change entries F _ j k = _
    rw [entries_apply]
    simp only [x,mat,AlgEquiv.symm_apply_apply,Matrix.of_apply]
    exact ha j k

def repUltra (K : Type) [Field K] (d : ℕ) (U : Ultrafilter ι) :
    Germ (U : Filter ι) (Rep K d) ≃+* Rep (Germ (U : Filter ι) K) d :=
  (RingEquiv.ofBijective (entryHom (K := K) (d := d) (U : Filter ι))
    (entry_bijective (U : Filter ι))).trans
    Matrix.toLinAlgEquiv'.toRingEquiv

end
end ComponentCosts.Systems
