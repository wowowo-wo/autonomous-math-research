import RootedBallCounts.Centers

namespace RootedBallCounts
namespace Distances
open Finset

variable {I : Type*} [Fintype I] {W : I → Type*} [∀ i, Fintype (W i)]

/-- A common family of admissible radii. Once the radii in use are known,
each numbered chart yields a short list which works for *all* ambient graphs
realizing it. The choice of the lists uses no positions in the ambient graph. -/
theorem boundaries (H : ∀ i, Distances (W i)) (geo : ∀ i, (H i).Geodesic)
    (n s q : ℕ) (hs : 10^7 ≤ s) (hq : budget n s ≤ q)
    (charts : Fintype.card I ≤ q) (size : ∀ i, Fintype.card (W i) ≤ n) :
    ∃ A ⊆ Icc (150*s) (300*s), 146*s ≤ A.card ∧
      ∀ B ⊆ A, B.card ≤ q → ∀ i, ∃ P : Finset (W i), P.card ≤ q^7 ∧
      ∀ {V : Type} [Fintype V] {G : Distances V} (C : Chart G (H i) s)
        {p : V} (m : G.Hub s p) {z : W i} {r : ℕ},
        r ∈ B → (H i).d C.root z ≤ 381*s →
        (m.dist (C.i z) = r ∨ m.dist (C.i z) = r+1) → z ∈ P := by
  classical
  choose D card hits using fun i => (H i).short_dictionary (geo i) s hs
  have qpos : 0 < q := lt_of_lt_of_le (Nat.succ_pos _) hq
  have ns : n ≤ q*s := by
    have h := (Nat.div_lt_iff_lt_mul (show 0 < s by omega)).mp
      (show 2000000*n/s < q from hq)
    omega
  have dict (i : I) : (D i).card ≤ 2*q^4 := by
    have b : budget (Fintype.card (W i)) s ≤ q :=
      (Nat.succ_le_succ (Nat.div_le_div_right (Nat.mul_le_mul_left _ (size i)))).trans hq
    exact (card i).trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left b 4))
  obtain ⟨A,ran,many,small⟩ := retain D s q qpos charts (fun i => (size i).trans ns) dict
  refine ⟨A,ran,many,?_⟩
  intro B sub few i
  obtain ⟨P,k,t⟩ := positions (D i) B q few (fun r hr => small r (sub hr) i)
  refine ⟨P,k,?_⟩
  intro V inst G C p m z r hr hz h
  have hi := (mem_Icc.mp (ran (sub hr))).2
  obtain ⟨f,hf,eq⟩ := hits i C hz (show m.dist (C.i z) ≤ 300*s+1 by omega)
    m.weight m.ab m.ac m.far (m.nearest (C.i z))
  exact t r hr f hf z (by rw [eq]; exact h)

end Distances
end RootedBallCounts
