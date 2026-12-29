import RankFour.CycleProfile
import RankFour.SignedCompile

/-! Signed group relations realized by a single finite undirected graph.
The sets U are the nonedges, excluding the diagonal. -/

namespace RankFour.Signed

open Module

variable {α β : Type}

def Solvable (W : β → FreeGroup α) (neg : β → Bool) (K : Type) [Field K] (d : ℕ) : Prop :=
  ∃ v : α → (End K (Fin d → K))ˣ, ∀ b,
    (FreeGroup.lift v (W b)).val = if neg b then -1 else 1

/-- The exact finite-rank assertion for one graph, in every characteristic except two. -/
def RankProfile (W : β → FreeGroup α) (neg : β → Bool)
    {ι : Type} [Finite ι] (U : ι → Set ι) : Prop :=
  ∀ (K : Type) [Field K], (2 : K) ≠ 0 → fractional K U = 4 ∧
    ∀ d r : ℕ, 0 < d →
      (BlockFit K U d r ↔ 4*d < r ∨ (r = 4*d ∧ Solvable W neg K d))

theorem rank_profile {I T : Type} [Finite I] [Finite T]
    (s : CycleGraph.Data I T) (W : β → FreeGroup α) (neg : β → Bool)
    (h : ∀ (K : Type) [Field K] (d : ℕ) [NeZero d],
      (∃ v : I → (End K (Fin d → K))ˣ, ∀ t, (s.product v t)^2 = 1 ∧
        finrank K (LinearMap.range ((s.product v t).val - 1)) ≤ 1) ∧
      ((∃ v : I → (End K (Fin d → K))ˣ, ∀ t, s.product v t = 1) ↔
        ∃ v : α → (End K (Fin d → K))ˣ, Realizes W neg 0 v)) :
    RankProfile W neg s.adj := by
  intro K _ two
  have prof := s.profile two (fun d hd => by
    let : NeZero d := ⟨hd.ne'⟩
    exact (h K d).1)
  refine ⟨prof.1,fun d r hd => ?_⟩
  let : NeZero d := ⟨hd.ne'⟩
  rw [prof.2 d r hd, (h K d).2]
  simp only [Solvable, exact_iff]

theorem realization [Finite β] (W : β → FreeGroup α) (neg : β → Bool) :
    ∃ (ι : Type) (_ : Finite ι) (U : ι → Set ι), (∀ i, i ∉ U i) ∧
      (∀ i j, j ∈ U i → i ∈ U j) ∧ RankProfile W neg U := by
  obtain ⟨I,T,fi,ft,s,h⟩ := compile W neg
  exact ⟨s.Vertex, inferInstance, s.adj, s.irrefl, fun _ _ => s.symm,
    rank_profile s W neg h⟩

end RankFour.Signed
