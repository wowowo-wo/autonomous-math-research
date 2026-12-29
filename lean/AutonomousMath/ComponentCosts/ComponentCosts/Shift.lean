import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace ComponentCosts

variable {K : Type} [Field K] {d : ℕ}

private theorem oneRow (T : Module.End K (Fin d → K)) (j : Fin d)
    (h : ∀ x i, i ≠ j → T x i = 0) :
    Module.finrank K (LinearMap.range T) ≤ 1 := by
  let v : Fin d → K := fun i => if i = j then 1 else 0
  have hv : v ≠ 0 := fun e => by simpa [v] using congrFun e j
  rw [← finrank_span_singleton (K := K) hv]
  apply Submodule.finrank_mono
  rintro _ ⟨x, rfl⟩
  apply Submodule.mem_span_singleton.mpr
  refine ⟨T x j, ?_⟩
  funext i
  by_cases hi : i = j
  · simp [v, hi]
  · simp [v, hi, h x i hi]

private def shuffle (i : Fin d) : Fin d :=
  ⟨if i.val < (d+1)/2 then 2*i.val else 2*(i.val - (d+1)/2)+1, by split <;> omega⟩

private def unshuffle (i : Fin d) : Fin d :=
  ⟨if i.val % 2 = 0 then i.val/2 else (d+1)/2 + i.val/2, by split <;> omega⟩

private def stepMap : Module.End K (Fin d → K) :=
  LinearMap.pi fun i => if h : i.val+1 < d then LinearMap.proj ⟨i.val+1,h⟩ else 0

private theorem step_apply (x : Fin d → K) (i : Fin d) :
    stepMap x i = if h : i.val+1 < d then x ⟨i.val+1,h⟩ else 0 := by
  simp only [stepMap, LinearMap.pi_apply]
  split <;> rfl

private theorem twice_apply (x : Fin d → K) (i : Fin d) :
    stepMap (stepMap x) i = if h : i.val+2 < d then x ⟨i.val+2,h⟩ else 0 := by
  rw [step_apply]
  split
  · rw [step_apply]
  · split <;> first | rfl | omega

private def alt : Module.End K (Fin d → K) :=
  LinearMap.pi fun i => if i.val % 2 = 0 then LinearMap.proj i else 0

private theorem alt_apply (x : Fin d → K) (i : Fin d) :
    alt x i = if i.val % 2 = 0 then x i else 0 := by
  simp only [alt, LinearMap.pi_apply]
  split <;> rfl

private def back : Module.End K (Fin d → K) :=
  LinearMap.pi fun i =>
    if i.val % 2 = 0 then -LinearMap.proj ⟨i.val-1, by omega⟩
    else LinearMap.proj ⟨i.val-1, by omega⟩

private theorem back_apply (x : Fin d → K) (i : Fin d) :
    back x i = if i.val % 2 = 0 then -x ⟨i.val-1, by omega⟩
      else x ⟨i.val-1, by omega⟩ := by
  simp only [back, LinearMap.pi_apply]
  split <;> rfl

theorem shiftWitness (K : Type) [Field K] (d : ℕ) [NeZero d] :
    ∃ A A' B C D : Module.End K (Fin d → K), A' * A = 1 ∧
      Module.finrank K (LinearMap.range (A * (B * B) - B * A)) ≤ 1 ∧
      C * (B * B) = (B * B) * C ∧
      Module.finrank K (LinearMap.range (D * (C * B) - (1 + D * (B * C)))) ≤ 1 := by
  let A : Module.End K (Fin d → K) := LinearMap.pi fun i => LinearMap.proj (shuffle i)
  let A' : Module.End K (Fin d → K) := LinearMap.pi fun i => LinearMap.proj (unshuffle i)
  have hd := NeZero.ne d
  refine ⟨A, A', stepMap, alt, back, ?_, ?_, ?_, ?_⟩
  · apply LinearMap.ext
    intro x
    funext i
    change x (shuffle (unshuffle i)) = x i
    congr 1
    apply Fin.ext
    simp only [shuffle, unshuffle]
    (repeat' split) <;> omega
  · apply oneRow _ ⟨(d+1)/2-1, by omega⟩
    intro x i hi
    replace hi := mt Fin.ext hi
    change stepMap (stepMap x) (shuffle i) - stepMap (A x) i = 0
    rw [sub_eq_zero, twice_apply, step_apply]
    simp only [A, LinearMap.pi_apply, LinearMap.proj_apply, shuffle] at *
    (repeat' split) <;> first | rfl | omega | (apply congrArg x; apply Fin.ext; dsimp; omega)
  · apply LinearMap.ext
    intro x
    funext i
    change alt (stepMap (stepMap x)) i = stepMap (stepMap (alt x)) i
    simp only [alt_apply, twice_apply]
    split_ifs <;> first | rfl | omega
  · apply oneRow _ 0
    intro x i hi
    have hp : i.val ≠ 0 := fun e => hi (Fin.ext e)
    change back (alt (stepMap x)) i - (x i + back (stepMap (alt x)) i) = 0
    have hl : i.val-1+1 < d := by omega
    have he : (⟨i.val-1+1,hl⟩ : Fin d) = i := Fin.ext (by simp only; omega)
    simp only [back_apply, alt_apply, step_apply, dite_eq_left hl, he]
    split_ifs <;> first | omega | simp
end ComponentCosts
