import Rips.RankBound

namespace Rips.Lower
noncomputable section

variable {X K : Type} [Field K]

/-- On a finite vertex set, a chain is a linear functional supported on the
ordered simplices. Its positive-degree boundary acts by precomposition with the coboundary. -/
def chainCycles (K : Type) [Field K] (q : ℕ) (S : List X → Prop) :
    Submodule K ((List X → K) → K) where
  carrier := {z | (∀ f g, z (f + g) = z f + z g) ∧ (∀ (c : K) f, z (c • f) = c * z f) ∧
    (∀ f, (∀ l : List X, l.length = q+1 → S l → f l = 0) → z f = 0) ∧
    (0 < q → ∀ f, z (delta f) = 0)}
  zero_mem' := by simp
  add_mem' := by
    intro z w hz hw
    refine ⟨fun f g => ?_,fun c f => ?_,fun f h => ?_,fun hq f => ?_⟩
    · simp only [Pi.add_apply,hz.1,hw.1,add_add_add_comm]
    · simp only [Pi.add_apply,hz.2.1,hw.2.1,mul_add]
    · exact (congrArg₂ (· + ·) (hz.2.2.1 f h) (hw.2.2.1 f h)).trans (add_zero _)
    · exact (congrArg₂ (· + ·) (hz.2.2.2 hq f) (hw.2.2.2 hq f)).trans (add_zero _)
  smul_mem' := by
    intro c z hz
    refine ⟨fun f g => ?_,fun d f => ?_,fun f h => ?_,fun hq f => ?_⟩
    · simp only [Pi.smul_apply,hz.1,smul_add]
    · simp only [Pi.smul_apply,hz.2.1,smul_eq_mul,mul_left_comm]
    · exact (congrArg (c • ·) (hz.2.2.1 f h)).trans (smul_zero _)
    · exact (congrArg (c • ·) (hz.2.2.2 hq f)).trans (smul_zero _)

def simplexBoundary (K : Type) [Field K] (l : List X) (f : List X → K) := delta f l

/-- Intersect the span of the alternating boundaries with the cycle space.
This definition also makes sense for predicates not closed under faces. -/
def chainBoundaries (K : Type) [Field K] (q : ℕ) (S : List X → Prop) :
    Submodule K (chainCycles K q S) :=
  (Submodule.span K {b | ∃ l, l.length = q+2 ∧ S l ∧ b = simplexBoundary K l}).comap
    (chainCycles K q S).subtype

abbrev Homology (K : Type) [Field K] (q : ℕ) (S : List X → Prop) :=
  (chainCycles K q S) ⧸ chainBoundaries K q S

variable {q : ℕ} {S T U : List X → Prop}

def pushCycles (K : Type) [Field K] (q : ℕ) (sub : ∀ l, S l → T l) :
    chainCycles K q S →ₗ[K] chainCycles K q T where
  toFun z := ⟨z.val,z.property.1,z.property.2.1,fun f h => z.property.2.2.1 f (fun l hl hs => h l hl (sub l hs)),z.property.2.2.2⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def pushH (K : Type) [Field K] (q : ℕ) (sub : ∀ l, S l → T l) :
    Homology K q S →ₗ[K] Homology K q T :=
  (chainBoundaries K q S).mapQ (chainBoundaries K q T) (pushCycles K q sub) (by
    intro z hz
    exact Submodule.span_mono (by
      rintro b ⟨l,hl,hs,e⟩
      exact ⟨l,hl,sub l hs,e⟩) (show z.val ∈ Submodule.span K
        {b | ∃ l, l.length = q+2 ∧ S l ∧ b = simplexBoundary K l} from hz))

def integrate (f : List X → K) (hf : ∀ l : List X, l.length = q+2 → S l → delta f l = 0) :
    Homology K q S →ₗ[K] K :=
  (chainBoundaries K q S).liftQ ((LinearMap.proj f : ((List X → K) → K) →ₗ[K] K).comp
    (chainCycles K q S).subtype) (by
      intro z hz
      have h : Submodule.span K {b | ∃ l, l.length = q+2 ∧ S l ∧ b = simplexBoundary K l} ≤
          LinearMap.ker (LinearMap.proj f : ((List X → K) → K) →ₗ[K] K) := by
        apply Submodule.span_le.mpr
        rintro b ⟨l,hl,hs,rfl⟩
        exact hf l hl hs
      exact h (show z.val ∈ _ from hz))

namespace Pairing
open Classical

variable {I : Type} [MetricSpace X] [LinearOrder X] {r : ℝ}
    (P : Pairing X K I q r)
    (lo : ∀ l, small 1 l → l.Pairwise (· < ·) → S l)
    (hi : ∀ l, T l → small r l)

def fundamental (i : I) : Homology K q S :=
  (chainBoundaries K q S).mkQ ⟨⇑(P.test i),map_add _,map_smul _,fun f h =>
    P.support i f (fun l hl hs ho => h l hl (lo l hs ho)),fun _ => P.kills i⟩

variable [Fintype I] {V : Type} [AddCommGroup V] [Module K V]

include P lo hi in
theorem homology_factor_bound [Module.Finite K V] (sub : ∀ l, S l → T l)
    (a : Homology K q S →ₗ[K] V) (b : V →ₗ[K] Homology K q T)
    (h : b.comp a = pushH K q sub) :
    Fintype.card I ≤ Module.finrank K V := by
  have ind : LinearIndependent K (fun i => a (P.fundamental lo i)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc j
    let L := integrate (q := q) (S := T) (P.co j) (fun l hl ht => P.closed j l hl (hi l ht))
    have e := congrArg (L.comp b) hc
    have eq (i : I) : (L.comp b) (a (P.fundamental lo i)) = if i = j then 1 else 0 := by
      change L ((b.comp a) _) = _
      rw [h]
      exact P.dual i j
    simp only [map_sum,map_smul,eq,map_zero,smul_eq_mul] at e
    simpa [mul_ite] using e
  exact ind.fintype_card_le_finrank

end Pairing
end
end Rips.Lower
