import ComponentCosts.TablesUltra
import ComponentCosts.UniversalComparison

namespace ComponentCosts.Systems

open Module Slots Filter

variable {K L : Type} [Field K] [Field L] {d e : ℕ}

theorem transfer_of_hom (f : Rep L e →+* Rep K d) : Transfers L e K d := by
  rintro α β _ _ p q ⟨v,h⟩
  have eval (a : Expr α) : a.eval (fun x => f (v x)) = f (a.eval v) := by
    induction a <;> simp_all only [Expr.eval,map_add,map_mul,map_intCast]
  exact ⟨fun x => f (v x),fun i => by rw [eval,eval,h]⟩

theorem transfer_finite_iff [Finite L] :
    Transfers L e K d ↔ Nonempty (Rep L e →+* Rep K d) :=
  ⟨hom_of_finite,fun ⟨f⟩ => transfer_of_hom f⟩

theorem transfer_of_germ {ι : Type} {F : Filter ι} [F.NeBot]
    (f : Rep L e →+* Germ F (Rep K d)) : Transfers L e K d := by
  rintro α β _ _ p q ⟨v,h⟩
  have lift (x : α) : ∃ w : ι → Rep K d, (w : Germ F (Rep K d)) = f (v x) := by
    generalize f (v x) = g
    exact Germ.inductionOn g fun w => ⟨w,rfl⟩
  choose w hw using lift
  let rep (i : ι) (x : α) := w x i
  have eval (a : Expr α) :
      Germ.coeRingHom F (fun i => a.eval (rep i)) = f (a.eval v) := by
    induction a with
    | var x => exact hw x
    | const z =>
      change Germ.coeRingHom F (z : ι → Rep K d) = f (z : Rep L e)
      rw [map_intCast,map_intCast]
    | add a b ha hb =>
      change Germ.coeRingHom F ((fun i => a.eval (rep i)) + (fun i => b.eval (rep i))) =
        f (a.eval v + b.eval v)
      rw [map_add,map_add,ha,hb]
    | mul a b ha hb =>
      change Germ.coeRingHom F ((fun i => a.eval (rep i)) * (fun i => b.eval (rep i))) =
        f (a.eval v * b.eval v)
      rw [map_mul,map_mul,ha,hb]
  have ok : ∀ᶠ i in F, ∀ j, (p j).eval (rep i) = (q j).eval (rep i) := by
    refine eventually_all.mpr fun j => ?_
    exact Germ.coe_eq.mp (((eval (p j)).trans (congrArg f (h j))).trans (eval (q j)).symm)
  obtain ⟨i,hi⟩ := ok.exists
  exact ⟨rep i,hi⟩

theorem transfer_ultrapower_iff :
    Transfers L e K d ↔
      ∃ (ι : Type) (U : Ultrafilter ι), Nonempty (Rep L e →+* Germ (U : Filter ι) (Rep K d)) :=
  ⟨hom_of_transfer,fun ⟨_,_,⟨f⟩⟩ => transfer_of_germ f⟩

end ComponentCosts.Systems

namespace ComponentCosts.Observations

open Systems Filter

/-- Universal comparison in the flexible class is precisely the existence
of a unital map into an ultrapower of the target matrix ring. -/
theorem ultrapower_criterion {μ ρ : ℝ} {S : Set ℝ} {K L : Type} [Field K] [Field L]
    {d e : ℕ} (hμ : 1 ≤ μ) (hρ : 1 ≤ ρ) (bad : LocalObstruction S (μ*μ) ρ)
    (hd : 0 < d) (he : 0 < e) :
    (∀ P : Input 1, P.onScales S → P.resolved ρ →
      e * P.cost hμ K d ≤ d * P.cost hμ L e) ↔
    ∃ (ι : Type) (U : Ultrafilter ι), Nonempty (Rep L e →+* Germ (U : Filter ι) (Rep K d)) := by
  rw [universal_comparison hμ hρ hd he, or_iff_right (not_not.mpr bad),
    transfer_ultrapower_iff]

end ComponentCosts.Observations
