import ShiftGraphs.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Fintype.EquivFin

/-! # Removing the last symbol by a power set coloring -/

namespace ShiftGraphs.Lower

variable {A : Type} {F : A → A → Prop} {m P : ℕ}

/-- We only compare valid words. A color may depend arbitrarily on the
coordinates beyond the end of a word. The last edge is explicit because
a slide between one-letter words would otherwise have no constraint. -/
def Separates (F : A → A → Prop) (m : ℕ) (c : Word A → Fin P) : Prop :=
  ∀ x y, Valid F m x → Valid F m y → Slide m x y →
    F (x (m - 1)) (y (m - 1)) → c x ≠ c y

/-- All valid right extensions contribute a color. In particular the set is
empty for a word that has no valid extension. -/
private theorem shorten (c : Word A → Fin P) (hc : Separates F (m + 2) c) :
    ∃ b : Word A → Fin (2 ^ P), Separates F (m + 1) b := by
  let S := fun x : Word A => {i : Fin P | ∃ u : Word A, Valid F (m + 2) u ∧
    (∀ k : ℕ, k < m + 1 → u k = x k) ∧ c u = i}
  let e : Set (Fin P) ≃ Fin (2 ^ P) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_set, Fintype.card_fin, Fintype.card_fin])
  refine ⟨e ∘ S, ?_⟩
  intro x y vx vy sl last he
  have eq : S x = S y := e.injective he
  let u : Word A := fun k => if k = 0 then x 0 else y (k - 1)
  have hux (k : ℕ) (hk : k < m + 1) : u k = x k := by
    cases k with
    | zero => simp [u]
    | succ i => simpa [u] using sl i hk
  have huy (k : ℕ) : u (k + 1) = y k := by simp [u]
  have vu : Valid F (m + 2) u := by
    intro k hk
    cases k with
    | zero =>
      rw [hux 0 (by omega), huy]
      by_cases h : 1 < m + 1
      · rw [sl 0 h]
        exact vx 0 h
      · have hm : m = 0 := by omega
        simpa [hm] using last
    | succ i =>
      rw [huy, huy]
      exact vy i (by omega)
  have hu : c u ∈ S x := ⟨u, vu, hux, rfl⟩
  rw [eq] at hu
  obtain ⟨v, vv, hv, hcv⟩ := hu
  apply hc u v vu vv (fun i hi => (hv i (by omega)).trans (huy i).symm) _ hcv.symm
  change F (u (m + 1)) (v (m + 1))
  rw [huy, ← hv m (by omega)]
  exact vv m (by omega)

/-- Starting from words with `m` edges, delete one position in each round. -/
theorem powersets (c : Word A → Fin P) (hc : Separates F (m + 1) c) :
    ∃ b : A → Fin (Nat.iterate (fun i : ℕ => 2 ^ i) m P),
      ∀ x y, F x y → b x ≠ b y := by
  induction m generalizing P with
  | zero =>
    refine ⟨fun x => c (fun _ => x), ?_⟩
    intro x y h
    exact hc _ _ (by intro i hi; omega) (by intro i hi; omega) (by intro i hi; omega) h
  | succ m ih =>
    obtain ⟨c', hc'⟩ := shorten c hc
    exact ih c' hc'

end ShiftGraphs.Lower
