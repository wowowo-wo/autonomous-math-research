import ComponentCosts.Costs

namespace ComponentCosts.Gadget

variable {X I K : Type} [DecidableEq X] [Field K] {d e r s : ℕ}

private theorem map_delta (f : (Fin d → K) →ₗ[K] (Fin e → K))
    (x y : X) (w : Fin d → K) :
    f.compLeft X (delta x y w) = delta x y (f w) := by
  funext z
  change f ((Pi.single x w : X → Fin d → K) z - (Pi.single y w : X → Fin d → K) z) =
    (Pi.single x (f w) : X → Fin e → K) z - (Pi.single y (f w) : X → Fin e → K) z
  rw [map_sub]
  by_cases hx : z = x <;> by_cases hy : z = y <;> simp [Pi.single_apply, hx, hy] <;> grind

private theorem delta_add (x y : X) (u v : Fin d → K) :
    delta x y (u+v) = delta x y u + delta x y v := by
  let L := LinearMap.single K (fun _ : X => Fin d → K) x -
    LinearMap.single K (fun _ : X => Fin d → K) y
  exact map_add L u v

theorem Test.add {R : I → Set X} {D : X → X → ℝ} {q : ℝ}
    (h : Test R D q K d r) (g : Test R D q K e s) :
    Test R D q K (d+e) (r+s) := by
  obtain ⟨A, fa, j, t, v, ca, ta, va, ha⟩ := h
  obtain ⟨B, fb, k, u, w, cb, tb, vb, hb⟩ := g
  let E : ((Fin d → K) × (Fin e → K)) ≃ₗ[K] (Fin (d+e) → K) :=
    LinearEquiv.ofFinrankEq _ _ (by simp [Module.finrank_prod])
  let F := E.toLinearMap.comp (LinearMap.inl K (Fin d → K) (Fin e → K))
  let G := E.toLinearMap.comp (LinearMap.inr K (Fin d → K) (Fin e → K))
  refine ⟨A ⊕ B, inferInstance, Sum.elim j k, Sum.elim t u,
    Sum.elim (fun a => F.compLeft X (v a)) (fun b => G.compLeft X (w b)),
    ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_sum]
    exact Nat.add_le_add ca cb
  · exact Sum.rec ta tb
  · rintro (a|b) P valid
    · apply va a (P.comap (F.compLeft X))
      intro x hx y hy hd z
      rw [Submodule.mem_comap, map_delta]
      exact valid x hx y hy hd _
    · apply vb b (P.comap (G.compLeft X))
      intro x hx y hy hd z
      rw [Submodule.mem_comap, map_delta]
      exact valid x hx y hy hd _
  · intro i x hx y hy z P active
    obtain ⟨⟨a,b⟩,rfl⟩ := E.surjective z
    have h₁ := ha i x hx y hy a (P.comap (F.compLeft X))
      (fun l => active (.inl l))
    have h₂ := hb i x hx y hy b (P.comap (G.compLeft X))
      (fun l => active (.inr l))
    rw [Submodule.mem_comap, map_delta] at h₁ h₂
    have eq : E (a,b) = F a + G b := by
      change E (a,b) = E (a,0) + E (0,b)
      rw [← map_add]
      simp
    rw [eq, delta_add]
    exact P.add_mem h₁ h₂

end ComponentCosts.Gadget

namespace ComponentCosts.Observations.Input

theorem cost_add (P : Input 1) {μ : ℝ} (hμ : 1 ≤ μ) (K : Type) [Field K] (d e : ℕ) :
    P.cost hμ K (d+e) ≤ P.cost hμ K d + P.cost hμ K e := by
  classical
  have fit (n : ℕ) := (budget_iff_test P hμ K n (P.cost hμ K n)).mp
    ((cost_le P hμ K n _).mp le_rfl)
  exact (cost_le P hμ K _ _).mpr ((budget_iff_test P hμ K _ _).mpr
    (Gadget.Test.add (fit d) (fit e)))

end ComponentCosts.Observations.Input
