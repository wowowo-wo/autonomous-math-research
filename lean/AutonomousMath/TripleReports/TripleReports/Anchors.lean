import TripleReports.Comparison
import TripleReports.Envelope
import Mathlib.Data.Fintype.Prod

/-! Five anchors give a quadratic collection of observations. We index
ordered rows, possibly repeated. Rows with repeated labels are ignored. -/
namespace TripleReports

namespace Anchors

variable {V : Type} {H : Finset V} {d e : ArrayOn V} {A B : ℝ}

abbrev Slot (H : Finset V) := H × V × V × Fin 3
abbrev Data (H : Finset V) := Slot H → ℝ × ℝ

def labels (v : Slot H) : V × V × V :=
  let (w,i,j,c) := v
  if c = 0 then (w.val,i,j) else if c = 1 then (i,w.val,j) else (i,j,w.val)

def Recorded (H : Finset V) (A : ℝ) (d : ArrayOn V) (U : Data H) : Prop :=
  ∀ v : Slot H, ∀ x y z, labels v = (x,y,z) → x ≠ y → x ≠ z → y ≠ z →
    Near A (table d x y z).1 (U v).1 ∧ Near A (table d x y z).2 (U v).2

theorem slot_count [Fintype V] (h : H.card = 5) :
    Fintype.card (Slot H) = 15 * Fintype.card V ^ 2 := by
  simp [Slot,Fintype.card_prod,h]
  ring

private theorem pick (x y z : V) (h : x ∈ H ∨ y ∈ H ∨ z ∈ H) :
    ∃ v : Slot H, labels v = (x,y,z) := by
  rcases h with hx|hy|hz
  · exact ⟨(⟨x,hx⟩,y,z,0),rfl⟩
  · exact ⟨(⟨y,hy⟩,x,z,1),rfl⟩
  · exact ⟨(⟨z,hz⟩,x,y,2),rfl⟩

private theorem restrict_metric (S : Finset V) (h : IsMetric d) :
    IsMetric (fun i j : S => d i.val j.val) :=
  ⟨fun i j => h.nonneg i j,fun i => h.refl i,fun i j ne => h.pos i j (mt Subtype.ext ne),
    fun i j => h.symm i j,fun i j k => h.triangle i j k⟩

theorem compare (h : H.card = 5) (ha : 1 ≤ A) (hb : 1 ≤ B)
    (hd : IsMetric d) (he : IsMetric e) {U : Data H}
    (p : Recorded H A d U) (q : Recorded H B e U) (x y : V) :
    d x y ≤ fullFactor (A*B) * e x y := by
  classical
  let S := insert x (insert y H)
  have hs : H ⊆ S := fun _ hv => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv)
  have hn : 5 ≤ Fintype.card S := by
    rw [Fintype.card_coe, ← h]
    exact Finset.card_le_card hs
  have key (i j k : S) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
      i.val ∈ H ∨ j.val ∈ H ∨ k.val ∈ H := by
    have hi := i.property
    have hj := j.property
    have hk := k.property
    simp only [S, Finset.mem_insert] at hi hj hk
    have a : i.val ≠ j.val := mt Subtype.ext ij
    have b : i.val ≠ k.val := mt Subtype.ext ik
    have c : j.val ≠ k.val := mt Subtype.ext jk
    grind only
  refine full_comparison hn (one_le_mul_of_one_le_of_one_le ha hb)
    (restrict_metric S hd) (restrict_metric S he) ?_ ⟨x,by simp [S]⟩ ⟨y,by simp [S]⟩
  intro i j k ij ik jk
  obtain ⟨v,eq⟩ := pick _ _ _ (key i j k ij ik jk)
  obtain ⟨p₁,p₂⟩ := p v _ _ _ eq (mt Subtype.ext ij) (mt Subtype.ext ik) (mt Subtype.ext jk)
  obtain ⟨q₁,q₂⟩ := q v _ _ _ eq (mt Subtype.ext ij) (mt Subtype.ext ik) (mt Subtype.ext jk)
  exact ⟨p₁.trans q₁.symm (zero_le_one.trans ha) (zero_le_one.trans hb),
    p₂.trans q₂.symm (zero_le_one.trans ha) (zero_le_one.trans hb)⟩

theorem decode (h : H.card = 5) :
    ∃ D : Data H → ArrayOn V, (∀ U, IsMetric (D U)) ∧
      ∀ U A, 1 ≤ A → ∀ d, IsMetric d → Recorded H A d U →
        ∀ x y, Near (optimum fullFactor A) (d x y) (D U x y) := by
  have solve (U : Data H) : ∃ m, IsMetric m ∧
      ∀ A, 1 ≤ A → ∀ d, IsMetric d → Recorded H A d U →
        ∀ x y, Near (optimum fullFactor A) (d x y) (m x y) := by
    let I := {v : ℝ × ArrayOn V // 1 ≤ v.1 ∧ IsMetric v.2 ∧ Recorded H v.1 v.2 U}
    by_cases hi : Nonempty I
    · let z (i : I) := i.val.2
      let r (i : I) := optimum fullFactor i.val.1
      have met (i : I) : IsMetric (z i) := i.property.2.1
      have pos (i : I) : 0 < r i := zero_lt_one.trans_le (one_le_optimum_full i.property.1)
      have pair (i j : I) (x y : V) : z i x y ≤ r i * r j * z j x y :=
        (compare h i.property.1 j.property.1 (met i) (met j)
          i.property.2.2 j.property.2.2 x y).trans
          (mul_le_mul_of_nonneg_right (feasible_optimum_full _ _ i.property.1 j.property.1)
            ((met j).nonneg _ _))
      obtain ⟨m,hm,ok,_⟩ := common_metric z r met pos pair
      exact ⟨m,hm,fun a ha b hb he => ok ⟨(a,b),ha,hb,he⟩⟩
    obtain ⟨m,hm⟩ := metric_exists V
    exact ⟨m,hm,fun a ha b hb he => (hi ⟨⟨(a,b),ha,hb,he⟩⟩).elim⟩
  choose D hD a using solve
  exact ⟨D,hD,a⟩

theorem sparse_recovery [Fintype V] (hn : 5 ≤ Fintype.card V) :
    ∃ H : Finset V, H.card = 5 ∧ Fintype.card (Slot H) = 15 * Fintype.card V ^ 2 ∧
      ∃ D : Data H → ArrayOn V, (∀ U, IsMetric (D U)) ∧
      ∀ U A, 1 ≤ A → ∀ d, IsMetric d → Recorded H A d U →
        ∀ x y, Near (optimum fullFactor A) (d x y) (D U x y) := by
  obtain ⟨H,_,h⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset V)) (by simpa using hn : 5 ≤ (Finset.univ : Finset V).card)
  exact ⟨H,h,slot_count h,decode h⟩

end Anchors
end TripleReports
