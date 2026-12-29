import RankFour.CycleGraph

/-! Gluing the local matrix factorizations to a single fitting matrix. -/

namespace RankFour.CycleGraph.Data

open Module

variable {I T : Type} (g : Data I T)

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {d : ℕ}

def glue {α : Type} (a : Slot → α) (b : I → Magic.Vertex → α)
    (c : T → α) : g.Vertex → α
  | .inl i => a i
  | .inr (.inl (j,u)) => b j u.val
  | .inr (.inr t) => c t

theorem glue_cell {α : Type} {a : Slot → α} {b : I → Magic.Vertex → α}
    {c : T → α} (h : ∀ j i, b j ((false,0),i) = a (g.loc j i))
    (j : I) (u : Magic.Vertex) : glue g a b c (g.cell j u) = b j u := by
  rcases u with ⟨k,i⟩
  by_cases e : k = (false, 0)
  · subst k
    exact (h j i).symm
  · simp [cell, e, glue]

theorem of_maps {ι : Type} [Finite ι] (adj : ι → Set ι) (X : ι → (Fin d → K) →ₗ[K] V)
    (Y : ι → V →ₗ[K] (Fin d → K))
    (diag : ∀ i, (Y i).comp (X i) = LinearMap.id)
    (off : ∀ i j, j ∈ adj i → (Y i).comp (X j) = 0) :
    BlockFit K adj d (finrank K V) := by
  classical
  let := Fintype.ofFinite ι
  let enc := LinearMap.lsum K (fun _ : ι => Fin d → K) K X
  let dec := LinearMap.pi Y
  have read (i j : ι) (x : Fin d → K) :
      (dec.comp enc) (Pi.single j x) i = Y i (X j x) := by
    change Y i (enc (Pi.single j x)) = _
    rw [show enc (Pi.single j x) = X j x from LinearMap.lsum_piSingle _ _ _ _ _ _]
  refine ⟨dec.comp enc, fun i x => (read i i x).trans (LinearMap.congr_fun (diag i) x),
    fun i j hj x => (read i j x).trans (LinearMap.congr_fun (off i j hj) x), ?_⟩
  exact (Submodule.finrank_mono (LinearMap.range_comp_le_range enc dec)).trans
    (LinearMap.finrank_range_le dec)

theorem glue_fit [Finite I] [Finite T]
    (X : Slot → (Fin d → K) →ₗ[K] V) (Y : Slot → V →ₗ[K] (Fin d → K))
    (P : I → Magic.Vertex → (Fin d → K) →ₗ[K] V)
    (Q : I → Magic.Vertex → V →ₗ[K] (Fin d → K))
    (R : T → (Fin d → K) →ₗ[K] V) (L : T → V →ₗ[K] (Fin d → K))
    (hXY : ∀ i j, (Y i).comp (X j) = if i = j then LinearMap.id else 0)
    (hPQ : ∀ j a, (Q j a).comp (P j a) = LinearMap.id)
    (hRL : ∀ t, (L t).comp (R t) = LinearMap.id)
    (hP : ∀ j i, P j ((false,0),i) = X (g.loc j i))
    (hQ : ∀ j i, Q j ((false,0),i) = Y (g.loc j i))
    (off : ∀ j a b, b ∈ Magic.neighbors a → (Q j a).comp (P j b) = 0)
    (out : ∀ t i, (L t).comp (P (g.wire t i) (Magic.output (g.neg t i))) = 0)
    (back : ∀ t i, (Q (g.wire t i) (Magic.output (g.neg t i))).comp (R t) = 0) :
    BlockFit K g.adj d (finrank K V) := by
  refine of_maps g.adj (glue g X P R) (glue g Y Q L) ?_ ?_
  · rintro (i | ⟨j,a⟩ | t)
    · exact (hXY i i).trans (ite_eq_left rfl)
    · exact hPQ j a
    · exact hRL t
  · rintro _ _ (⟨j,a,b,rfl,rfl,h⟩ | ⟨t,i,rfl,rfl⟩ | ⟨t,i,rfl,rfl⟩ | ⟨i,j,rfl,rfl,h⟩)
    · rw [glue_cell g hQ, glue_cell g hP]
      exact off j a b h
    · rw [port, glue_cell g hP]
      exact out t i
    · rw [port, glue_cell g hQ]
      exact back t i
    · exact (hXY i j).trans (ite_eq_right h)

end RankFour.CycleGraph.Data
