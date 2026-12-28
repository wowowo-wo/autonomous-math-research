import FlowTag
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The graph construction, including the component index and the size
estimate before the logarithm is taken. -/
noncomputable section
namespace FlowLift
open Finset FlowCube

variable {A V E I W D E₀ : Type} [Fintype A] [Fintype E] [DecidableEq E]

def Quality [Fintype D] [DecidableEq D] (G : Graph A V E) (H : Graph A W D) (ε : ℝ) : Prop :=
  Function.Injective H.label ∧
  ∀ y : A → A → ℝ, (∀ a b, 0 ≤ y a b) →
    (routes G y → routes H y) ∧
    (routes H y → routes G (fun a b => (1+ε)⁻¹ * y a b))

variable [Nonempty A] [Fintype I] [Nonempty I] [Fintype E₀]

theorem construct (G : Graph A V E) (G₀ : Graph A V E₀)
    (ε : ℝ) (hε : 0 < ε) (h₁ : ε ≤ 1)
    (c : V → Option A) (h₀ : G₀.label = G.label)
    (hcap : ∀ r, cost G r ≤ cost G₀ r)
    (hc : ∀ e, 0 < G.cap e → c (G.src e) = c (G.dst e))
    (hglue : ∀ y, (∀ a b, c (G.label a) ≠ c (G.label b) → y a b = 0) →
      passes G₀ y → passes G y)
    (ρ : I → PM V) (hs : sufficient G₀ ρ (ε / 3))
    (hcost : ∀ i, cost G₀ (ρ i) = 1)
    (hsep : ∀ a b : A, a ≠ b → ∃ i, 0 < (ρ i).d (G₀.label a) (G₀.label b))
    {N : ℕ} (ht : Transport (Fintype.card A) (ε / 3) N) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H : Graph A W (W × W)),
      Quality G H ε ∧ Fintype.card W ≤
        ((Fintype.card A + 1) * N) ^ Fintype.card I := by
  classical
  choose S F hn he hd using fun i => makeFactor G (ρ i) (show 0 < ε/3 by linarith) ht
  have hi : Function.Injective (fun a i => (F i).t a) := by
    intro a b hab
    by_contra h
    obtain ⟨i, hpos⟩ := hsep a b h
    have hai : (F i).t a = (F i).t b := congrFun hab i
    rw [h₀, ← he, hai, (cubePM (S i)).diag] at hpos
    exact (lt_irrefl _ hpos)
  let P := productPlan F hi
  let T := tagged P c
  let W := Option A × (∀ i, ↥(S i))
  let : DecidableEq W := Classical.typeDecidableEq W
  have : Nonempty W := ⟨T.t (Classical.arbitrary A)⟩
  refine ⟨W, inferInstance, inferInstance, realize T, ⟨T.inj, ?_⟩, ?_⟩
  · intro y hy
    constructor
    · intro h
      exact routes_of_passes (E := W × W) (realize T) y hy (forward T y (passes_of_routes G y h))
    intro h
    have hr := passes_of_routes (E := W × W) (realize T) y h
    refine routes_of_passes G _ (fun a b => mul_nonneg (by positivity) (hy a b))
      (hglue _ ?_ ?_)
    · intro a b hab
      rw [no_cross P c hc y hy hr a b hab, mul_zero]
    · refine transfer P ρ (fun i => projection i (cubePM (S i))) ε hε h₁ G₀ h₀ hs
        (fun i => (hcap _).trans_eq (hcost i)) he ?_ y hy (drop_tag P c y hr)
      intro i e
      exact (projected F hi i e (cubePM (S i)).d).trans_le (hd i e)
  · simp only [W, Fintype.card_prod, Fintype.card_option, Fintype.card_pi,
      Fintype.card_coe, mul_pow]
    apply Nat.mul_le_mul
    · exact Nat.le_self_pow (Fintype.card_ne_zero (α := I)) _
    · simpa using (prod_le_prod (s := (univ : Finset I))
        (f := fun i => (S i).card) (g := fun _ => N) (fun i _ => hn i))

#print axioms construct
end FlowLift
