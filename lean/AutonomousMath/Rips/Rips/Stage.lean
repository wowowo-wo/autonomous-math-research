import Rips.Residue
namespace Rips
open Finset Classical
noncomputable section

variable {X J : Type} [Fintype X] [MetricSpace X] {m L Q : ℕ} {r : Fin m → ℝ}

theorem event_mono (pos : ∀ i, 0 < r i) (grow : ∀ i j, i < j → 2*r i ≤ r j) :
    StrictMono r := by
  intro i j h
  linarith [pos i,grow i j h]

theorem stage (pos : ∀ i, 0 < r i) (grow : ∀ i j, i < j → 2*r i ≤ r j)
    (hl : 1 ≤ L) (hm : m^2 ≤ L) (hq : 1 ≤ Q) (hn : 4*Fintype.card X ≤ 2^Q)
    (S : Finset (Fin m)) (a : Fin m) (ha : a ∈ S) (hmax : ∀ j ∈ S, j ≤ a)
    (g : X → X) (T : Finset J) (U : J → Finset X) (x : J → X) (i t : J → Fin m)
    (valid : ∀ j ∈ T, i j ≤ t j ∧ t j ∈ S)
    (balls : ∀ j ∈ T, ∀ y ∈ U j, dist y (x j) ≤ 2*r (i j)) :
    ∃ f : X → X, (∀ y, g (f y) = g y ∧ dist y (f y) ≤ 4096*Q*r a) ∧
      (∑ j ∈ T, (env 8 (remCost L r (S.erase a) (i j) (t j))) ^ ((U j).image f).card) ≤
        ∑ j ∈ T, (env 8 (remCost L r S (i j) (t j))) ^ ((U j).image g).card := by
  have ht (j) (hj : j ∈ T) := hmax _ (valid j hj).2
  have small (j) (hj : j ∈ T) :
      2*8*(remCost L r (S.erase a) (i j) (t j)+prob L (r a) (r (i j))) ≤ 1 := by
    rw [rem_erase _ _ _ _ _ _ ha (ht j hj)]
    linarith only [rem_le pos hl S (i j) (t j),total_small pos grow hl hm (valid j hj).1]
  obtain ⟨f,hf,hs⟩ := split L Q hl hq hn _ (pos a) g T U x (fun j => r (i j))
    (fun j => remCost L r (S.erase a) (i j) (t j)) balls
    (fun j hj => ⟨pos _,(event_mono pos grow).monotone ((valid j hj).1.trans (ht j hj))⟩)
    (fun _ _ => rem_nn pos hl _ _ _) small
  refine ⟨f,hf,hs.trans_eq ?_⟩
  exact sum_congr rfl fun j hj => by rw [rem_erase _ _ _ _ _ _ ha (ht j hj)]
end
end Rips
