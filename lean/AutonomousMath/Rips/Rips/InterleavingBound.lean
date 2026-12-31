import Rips.Persistence

namespace Rips.Lower
noncomputable section

variable {X I K : Type} [Field K] [LinearOrder X] [MetricSpace X] [Fintype X] [Fintype I]

theorem Pairing.obstruct {q M : ℕ} {s c : ℝ} (P : Pairing X K I q (2*s))
    (big : M < Fintype.card I) {J : ℝ → Finset (Finset X)}
    (h : Monotone J) (lo : vr X 1 ⊆ J 1) (hi : ∀ t, J t ⊆ intrinsic X t)
    {V : Persistence K} (dim : V.Bounded M)
    (e : Interleaving (persistent K q h) V c) : s < c^2 := by
  by_contra! le
  have sub : J (c*(c*1)) ⊆ intrinsic X s :=
    (hi _).trans (intrinsic_mono X (by simpa [pow_two] using le))
  have a := fun l hs ho => tuples_mono lo l (small_vr l hs ho)
  have b := fun l ht => intrinsic_small s l (tuples_mono sub l ht)
  have nonneg : 0 ≤ c*1 := mul_nonneg (zero_le_one.trans e.one) zero_le_one
  obtain ⟨fin,hv⟩ := dim _ nonneg
  have one : 1 ≤ c*(c*1) := by simpa [pow_two] using one_le_pow₀ e.one (n := 2)
  exact big.not_ge ((P.homology_factor_bound a b (tuples_mono (h one))
    (e.f 1 zero_le_one) (e.g _ nonneg) (e.gf 1 zero_le_one)).trans hv)

theorem optimal_interleaving (C q N : ℕ) (hq : 1 ≤ q) (large : (base C q)^2 ≤ N) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : MetricSpace Y) (_ : LinearOrder Y), Fintype.card Y = N ∧
      ∀ (K : Type) [Field K] (V : Persistence K), V.Bounded (C*N) → ∀ (c : ℝ),
        (Nonempty (Interleaving (persistent K q (vr_mono Y)) V c) ∨
         Nonempty (Interleaving (persistent K q (intrinsic_mono Y)) V c)) →
        ((Nat.log (base C q) N - 1 : ℕ) : ℝ) < c^2 := by
  let s := Nat.log (base C q) N - 1
  obtain ⟨hs,n,near,le,high⟩ := scale_log (2*(C+1)) q N hq large
  obtain ⟨Y,I,fy,fi,m,ord,hcard,hI,H⟩ := padded n (2*(C+1)) s hs near q hq N le
  refine ⟨Y,fy,m,ord,hcard,?_⟩
  intro K field V dim c e
  obtain ⟨P⟩ := H K
  have gap : C*N < Fintype.card I := hI.symm ▸ scale_budget C q N n hq high
  rcases e with e|e
  · exact P.obstruct gap (vr_mono Y) (Finset.Subset.refl _) (vr_sub Y) dim (Classical.choice e)
  exact P.obstruct gap (intrinsic_mono Y) (vr_sub Y _) (fun _ => Finset.Subset.refl _) dim (Classical.choice e)

end
end Rips.Lower
