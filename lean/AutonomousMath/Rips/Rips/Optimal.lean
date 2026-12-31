import Rips.LowerBound
import Rips.ScaleLog

namespace Rips.Lower
open Classical Finset
noncomputable section

variable {X : Type} [LinearOrder X]

def Factors (K : Type) [Field K] (q B : ℕ) (S T : Finset (Finset X)) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module K V) (_ : Module.Finite K V),
    Module.finrank K V ≤ B ∧ ∃ (h : S ⊆ T)
      (a : Cohom K q (tuples T) →ₗ[K] V) (b : V →ₗ[K] Cohom K q (tuples S)),
      b.comp a = restrictH K q (tuples_mono h)

theorem Obstruction.excludes {q B M : ℕ} {S T : Finset (Finset X)}
    (h : Obstruction q M S T) (lt : B < M) {K : Type} [Field K] :
    ¬ Factors K q B S T := by
  rintro ⟨V,_,_,_,hv,sub,a,b,eq⟩
  exact lt.not_ge (((h.2 K sub).2 V a b eq).trans hv)

def base (C q : ℕ) := (4*(2*(C+1)+1)+1)^(6*q)

theorem optimal (C q N : ℕ) (hq : 1 ≤ q) (large : (base C q)^2 ≤ N) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : MetricSpace Y) (_ : LinearOrder Y), Fintype.card Y = N ∧
      ∀ (K : Type) [Field K] (c : ℝ), 1 ≤ c →
      (Factors K q (C*N) (vr Y 1) (vr Y (c^2)) ∨
       Factors K q (C*N) (intrinsic Y 1) (intrinsic Y (c^2))) →
        ((Nat.log (base C q) N - 1 : ℕ) : ℝ) < c^2 := by
  let s := Nat.log (base C q) N - 1
  obtain ⟨hs,n,near,le,high⟩ := scale_log (2*(C+1)) q N hq large
  obtain ⟨Y,fy,m,ord,hcard,H⟩ := lower_bound n (2*(C+1)) s hs near q hq N le
  refine ⟨Y,fy,m,ord,hcard,?_⟩
  intro K field c _ h
  by_contra! small
  have inc : intrinsic Y (c^2) ⊆ intrinsic Y s := by
    intro t ht
    obtain ⟨ne,z,hz⟩ := (intrinsic_iff _ _).mp ht
    exact (intrinsic_iff _ _).mpr ⟨ne,z,fun x hx => (hz x hx).trans small⟩
  have gap := scale_budget C q N n hq high
  rcases h with h|h
  · obtain ⟨V,_,_,_,hv,sub,a,b,e⟩ := h
    exact gap.not_ge ((((H _ _ (Subset.refl _) sub ((vr_sub Y _).trans inc)).2 K sub).2 V a b e).trans hv)
  obtain ⟨V,_,_,_,hv,sub,a,b,e⟩ := h
  exact gap.not_ge ((((H _ _ (vr_sub Y _) sub inc).2 K sub).2 V a b e).trans hv)

end
end Rips.Lower
