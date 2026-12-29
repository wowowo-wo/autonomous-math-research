import Multicoloring.Stretch
import Multicoloring.MagicClique

/-! At the clique bound, consecutive terminals have the same projection.
Identifying all terminals on a chain recovers the original fitting constraints. -/

namespace Multicoloring.Kneser.Stretch

open Module

variable {ι : Type} {U : ι → Set ι} {K : Type} [Field K] {d n r k : ℕ}

/-- The direct sum argument also
identifies the sum of the projections in the equality case. -/
theorem clique_bound {J V : Type} [Fintype J] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (a : J → ι) (hc : ∀ {i j}, i ≠ j → a j ∈ U (a i))
    {W : ι → Submodule K V} (rank : ∀ i, finrank K (W i) = d)
    (P : ι → End K V) (rangeP : ∀ i, LinearMap.range (P i) = W i)
    (idem : ∀ i, P i * P i = P i) (off : ∀ i j, j ∈ U i → P i * P j = 0) :
    Fintype.card J * d ≤ finrank K V ∧
      (Fintype.card J * d = finrank K V → ∑ i, P (a i) = 1) := by
  classical
  let A := fun i => W (a i)
  let e := LinearMap.lsum K (fun i => ↥(A i)) K (fun i => (A i).subtype)
  have read (i : J) (v : ∀ j, A j) : P (a i) (e v) = (v i).val := by
    simp only [e, LinearMap.lsum_apply, LinearMap.sum_apply]
    change P (a i) (∑ j, (v j).val) = _
    rw [map_sum, Finset.sum_eq_single i]
    · obtain ⟨a,ha⟩ := (show (v i).val ∈ LinearMap.range (P (a i)) by
        rw [rangeP]; exact (v i).property)
      rw [← ha]
      exact LinearMap.congr_fun (idem _) a
    · intro j _ hj
      obtain ⟨a,ha⟩ := (show (v j).val ∈ LinearMap.range (P (a j)) by
        rw [rangeP]; exact (v j).property)
      rw [← ha]
      exact LinearMap.congr_fun (off _ _ (hc hj.symm)) a
    · simp
  have inj : Function.Injective e := by
    intro x y hxy
    funext i
    exact Subtype.ext (by rw [← read i x, hxy, read])
  have dim : finrank K (∀ i, A i) = Fintype.card J * d := by
    simp [finrank_pi_fintype, A, rank]
  refine ⟨dim.ge.trans (LinearMap.finrank_le_finrank_of_injective inj), ?_⟩
  intro eq
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (dim.trans eq)).mp inj
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := onto x
  rw [LinearMap.sum_apply]
  simp only [read]
  change _ = e v
  simp [e,LinearMap.lsum_apply,LinearMap.sum_apply]

variable [Finite ι]

theorem independent_bound {J : Type} [Fintype J] (a : J → ι)
    (hc : ∀ {i j}, i ≠ j → a j ∈ U (a i))
    (fit : BlockFit K U d n) : Fintype.card J * d ≤ n := by
  obtain ⟨W,h⟩ := blockFit_iff.mp fit
  obtain ⟨P,rangeP,idem,off⟩ := Magic.projections h
  simpa using (clique_bound a hc h.1 P rangeP idem off).1

private def row (x : ι) (j : Fin k) (i : Fin (k+1)) :
    Option (Fin (r-1)) → Vertex ι r k
  | none => (x,.inl i)
  | some a => (x,.inr (j,a))

omit [Finite ι] in
private theorem adjacent (x : ι) (j : Fin k) (i : Fin (k+1))
    (h : i = j.castSucc ∨ i = j.succ) {a b : Option (Fin (r-1))} (hne : a ≠ b) :
    row x j i b ∈ adj U r k (row x j i a) := by
  cases a <;> cases b
  · exact (hne rfl).elim
  · exact ⟨rfl,h⟩
  · exact ⟨rfl,h⟩
  · exact ⟨rfl,rfl,fun e => hne (congrArg some e)⟩

private theorem count (hr : 3 ≤ r) : Fintype.card (Option (Fin (r-1))) = r := by
  rw [Fintype.card_option,Fintype.card_fin]
  omega

theorem lower [Nonempty ι] (hr : 3 ≤ r) (hk : 0 < k)
    (fit : BlockFit K (adj U r k) d n) : r*d ≤ n := by
  obtain ⟨x⟩ := ‹Nonempty ι›
  let j : Fin k := ⟨0,hk⟩
  simpa only [count hr] using independent_bound (row x j j.castSucc)
    (adjacent x j _ (.inl rfl)) fit

theorem contract (hr : 3 ≤ r) (_hk : 0 < k)
    (fit : BlockFit K (adj U r k) d (r*d)) : BlockFit K U d (r*d) := by
  obtain ⟨W,h⟩ := blockFit_iff.mp fit
  obtain ⟨P,rangeP,idem,off⟩ := Magic.projections h
  have step (x : ι) (j : Fin k) :
      P (x,.inl j.castSucc) = P (x,.inl j.succ) := by
    have sat (i : Fin (k+1)) (hi : i = j.castSucc ∨ i = j.succ) :
        P (x,.inl i) + ∑ a, P (x,.inr (j,a)) = 1 := by
      have e := (clique_bound (row x j i) (adjacent x j i hi)
        h.1 P rangeP idem off).2 (by simp only [count hr]; simp)
      rw [Fintype.sum_option] at e
      exact e
    exact add_right_cancel ((sat _ (.inl rfl)).trans (sat _ (.inr rfl)).symm)
  have same (x : ι) (i : Fin (k+1)) : W (x,.inl i) = W (x,.inl 0) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ j ih =>
      rw [← ih, ← rangeP, ← rangeP (x,.inl j.castSucc), step]
  refine blockFit_iff.mpr ⟨fun x => W (x,.inl 0), fun _ => h.1 _, ?_⟩
  rintro x T (rfl : T = U x)
  apply (h.2 (x,.inl 0) _ rfl).mono_right
  refine iSup_le fun y => iSup_le fun hy => ?_
  change W (y,.inl 0) ≤ _
  rw [← same y (Fin.last k)]
  have edge : (y,Sum.inl (Fin.last k)) ∈ adj U r k (x,.inl 0) :=
    ⟨hy,Or.inl ⟨rfl,rfl⟩⟩
  exact le_iSup_of_le _ (le_iSup_of_le edge le_rfl)

end Multicoloring.Kneser.Stretch
