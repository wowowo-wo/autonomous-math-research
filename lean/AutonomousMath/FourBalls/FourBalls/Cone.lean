import FourBalls.ConeFlat
import FourBalls.ConeFour
import Mathlib.Topology.MetricSpace.Basic

/-! # Flat and four-ball theorems for the metric quotient -/

namespace FourBalls
noncomputable section
open Filter SeparationQuotient
open scoped ENNReal

variable {X : Type*} [PseudoMetricSpace X]

/-- Identify cone representatives whose rescaled distances have ultralimit zero. -/
abbrev AsymptoticCone (D : ConeData X) := SeparationQuotient (Cone D)

private def descend {w : X → ℝ} (h : ∀ p q, |w p - w q| ≤ dist p q) :
    SeparationQuotient X → ℝ :=
  SeparationQuotient.lift w fun x y eq =>
    sub_eq_zero.mp (abs_nonpos_iff.mp ((h x y).trans_eq eq.dist_eq_zero))

private theorem descend_lip {w : X → ℝ} (h : ∀ p q, |w p - w q| ≤ dist p q) :
    ∀ p q, |descend h p - descend h q| ≤ dist p q :=
  surjective_mk.forall₂.2 (fun p q => h p q)

/-- Both the flat and its supporting functions descend to the metric quotient. -/
def Flat.quotient (A : Flat X) : Flat (SeparationQuotient X) where
  F x y z := SeparationQuotient.mk (A.F x y z)
  w₁ := descend A.lip₁
  w₂ := descend A.lip₂
  w₃ := descend A.lip₃
  w₄ := descend A.lip₄
  iso x y z u v w := A.iso x y z u v w
  lip₁ := descend_lip A.lip₁
  lip₂ := descend_lip A.lip₂
  lip₃ := descend_lip A.lip₃
  lip₄ := descend_lip A.lip₄
  sum := surjective_mk.forall.2 (fun p => A.sum p)
  val₁ x y z := A.val₁ x y z
  val₂ x y z := A.val₂ x y z
  val₃ x y z := A.val₃ x y z
  val₄ x y z := A.val₄ x y z

theorem Four.quotient {h : ℝ} (hit : Four X h) : Four (SeparationQuotient X) h := by
  intro a b c d p q r s ok
  obtain ⟨A,rfl⟩ := surjective_mk a
  obtain ⟨B,rfl⟩ := surjective_mk b
  obtain ⟨C,rfl⟩ := surjective_mk c
  obtain ⟨D,rfl⟩ := surjective_mk d
  obtain ⟨x,hx⟩ := hit A B C D p q r s
    ⟨ok.p0,ok.q0,ok.r0,ok.s0,ok.ab,ok.ac,ok.ad,ok.bc,ok.bd,ok.cd⟩
  exact ⟨mk x,hx.xa,hx.xb,hx.xc,hx.xd⟩

theorem flat_in_cone_with {ω : Ultrafilter ℕ} (free : (ω : Filter ℕ) ≤ atTop)
    (fin : D₃ X ≠ ⊤) (inf : D₄ X = ⊤) :
    ∃ D : ConeData X, D.ultra = ω ∧ Nonempty (Flat (AsymptoticCone D)) := by
  obtain ⟨D,rfl,⟨A⟩⟩ := cone_flat_with free fin inf
  exact ⟨D,rfl,⟨A.quotient⟩⟩

theorem flat_in_cone (fin : D₃ X ≠ ⊤) (inf : D₄ X = ⊤) :
    ∃ D : ConeData X, Nonempty (Flat (AsymptoticCone D)) := by
  obtain ⟨D,⟨A⟩⟩ := cone_flat fin inf
  exact ⟨D,⟨A.quotient⟩⟩

theorem four_in_cone (fin : D₄ X ≠ ⊤) (D : ConeData X) :
    Four (AsymptoticCone D) 0 :=
  (cone_four fin D).quotient

end
end FourBalls
