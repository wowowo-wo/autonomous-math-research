import FlowMain

/-! The construction may initially keep both orientations as parallel
undirected edges. Merge their capacities and remove loops on the same
vertices. The resulting graph has one capacity per unordered pair. -/
noncomputable section
namespace FlowLift
open Finset FlowSelection
variable {A V W D E : Type}

section
variable [Fintype D] [LinearOrder W] (H : Graph A W D)

def entry (i j : W) := ∑ e, if (H.src e, H.dst e) = (i,j) then H.cap e else 0

def merge : Graph A W (Coord W) where
  label := H.label
  src p := p.val.1
  dst p := p.val.2
  cap p := entry H p.val.1 p.val.2 + entry H p.val.2 p.val.1
  nn _ := by
    apply add_nonneg <;> exact sum_nonneg fun e _ => by split <;> simp [H.nn]

variable [Fintype W]

set_option maxHeartbeats 600000 in
theorem merge_cost (r : PM W) : cost (merge H) r = cost H r := by
  let f (i j : W) := entry H i j * r.d i j
  calc
    _ = ∑ p : Coord W, (f p.val.1 p.val.2 + f p.val.2 p.val.1) := by
      refine sum_congr rfl fun p _ => ?_
      simp only [merge, f, add_mul, r.symm p.val.2 p.val.1]
    _ = ∑ i, ∑ j, f i j := sum_upper f (by simp [f, r.diag])
    _ = ∑ p : W × W, f p.1 p.2 := (Fintype.sum_prod_type (fun p : W × W => f p.1 p.2)).symm
    _ = cost H r := by
      simp only [f, entry, sum_mul, ite_mul, zero_mul]
      rw [sum_comm]
      refine sum_congr rfl fun e _ => ?_
      simp

theorem merge_routes [DecidableEq D] [Fintype A] (y : A → A → ℝ)
    (hy : ∀ a b, 0 ≤ y a b) : routes (merge H) y ↔ routes H y := by
  rw [routes_iff _ y hy, routes_iff _ y hy]
  simp only [passes, merge_cost]
  rfl
end

variable [Fintype A] [Fintype V] [Fintype E] [DecidableEq E]

theorem simple_sparsification (G : Graph A V E) (hi : Function.Injective G.label)
    (hk : 2 ≤ Fintype.card A) {ε : ℝ} (hε : 0 < ε) (h1 : ε ≤ 1) :
    ∃ (W : Type) (_ : Fintype W) (_ : LinearOrder W) (H : Graph A W (Coord W)),
      (∀ p, H.src p = p.val.1 ∧ H.dst p = p.val.2) ∧ Quality G H ε ∧
      Real.log (Fintype.card W) ≤
        FlowSize.C ^ (Fintype.card A ^ 2) *
        (1 / Real.sqrt ε) ^ ((Fintype.card A).choose 2 - Fintype.card A - 1) *
        Real.log (2 / ε) := by
  obtain ⟨W, fw, dw, H, hq, hw⟩ := flow_sparsification G hi hk hε h1
  let ord := LinearOrder.lift' (Fintype.equivFin W) (Fintype.equivFin W).injective
  refine ⟨W, fw, ord, merge H, fun _ => ⟨rfl,rfl⟩, ⟨hq.1,?_⟩, hw⟩
  intro y hy
  have eq := merge_routes (D := W × W) H y hy
  exact ⟨fun h => eq.mpr ((hq.2 y hy).1 h), fun h => (hq.2 y hy).2 (eq.mp h)⟩

#print axioms merge_routes
#print axioms simple_sparsification
end FlowLift
