import ProductBarycenters.Laws
import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace Split
variable {X : Type} {d : X → X → ℝ}

def Test (d : X → X → ℝ) (f : X → ℝ) := ∀ x y, f x - f y ≤ d x y

noncomputable def W (d : X → X → ℝ) (μ ν : Law X) :=
  sSup {r | ∃ f, Test d f ∧ r = μ.avg f - ν.avg f}

private theorem zero_test (hd : Space d) : Test d (fun _ => 0) := by
  intro x y
  simpa using hd.nn x y

theorem W_le (hd : Space d) {μ ν : Law X} {c : ℝ}
    (h : ∀ f, Test d f → μ.avg f - ν.avg f ≤ c) : W d μ ν ≤ c := by
  apply csSup_le
  · exact ⟨_,_,zero_test hd,rfl⟩
  rintro _ ⟨f,hf,rfl⟩
  exact h f hf

private theorem against_point (μ : Law X) {f : X → ℝ} (hf : Test d f) (x : X) :
    μ.avg f - f x ≤ μ.avg (fun z => d z x) := by
  have h := μ.mono (f:=f) (g:=fun z => d z x + f x) (fun z => sub_le_iff_le_add.mp (hf z x))
  rw [μ.add (fun z => d z x) (fun _ => f x),μ.const] at h
  exact sub_le_iff_le_add.mpr h

theorem le_W (hd : Space d) (μ ν : Law X) {f : X → ℝ} (hf : Test d f) :
    μ.avg f - ν.avg f ≤ W d μ ν := by
  refine le_csSup ?_ ⟨f,hf,rfl⟩
  obtain ⟨x⟩ := μ.nonempty
  refine ⟨μ.avg (fun z => d z x) + ν.avg (fun z => d z x), ?_⟩
  rintro _ ⟨g,hg,rfl⟩
  have h := ν.mono (f:=fun _ => g x) (g:=fun z => d z x + g z)
    (fun z => by linarith [hg x z,hd.symm x z])
  rw [ν.const,ν.add (fun z => d z x) g] at h
  linarith [against_point μ hg x]

theorem W_space (hd : Space d) : Space (W d) := by
  have rev (μ ν : Law X) : W d μ ν ≤ W d ν μ := by
    apply W_le hd
    intro f hf
    have neg : Test d (fun x => -f x) := by
      intro x y
      linarith [hf y x,hd.symm x y]
    have cancel (ρ : Law X) : ρ.avg f + ρ.avg (fun x => -f x) = 0 := by
      rw [← ρ.add]
      simp
    linarith [le_W hd ν μ neg,cancel μ,cancel ν]
  refine ⟨?_, fun μ ν => le_antisymm (rev μ ν) (rev ν μ), ?_⟩
  · intro μ
    exact le_antisymm (W_le hd (by intros; simp)) (by simpa using le_W hd μ μ (zero_test hd))
  · intro μ ν ξ
    apply W_le hd
    intro f hf
    linarith [le_W hd μ ν hf,le_W hd ν ξ hf]

theorem W_atom (hd : Space d) (μ : Law X) (x : X) :
    W d μ (atom x) = μ.avg (fun z => d z x) := by
  refine le_antisymm (W_le hd (fun f hf => against_point μ hf x)) ?_
  have ht : Test d (fun z => d z x) := by
    intro i j
    linarith [hd.tri i j x]
  simpa [atom,hd.self] using le_W hd μ (atom x) ht

end Split
