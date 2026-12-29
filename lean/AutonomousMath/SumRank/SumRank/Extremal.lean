import SumRank.Threshold
import SumRank.LevelsBase

/-! # The extremal function model of the injective hull -/


namespace SumRank
noncomputable section
open Finset Equiv

namespace Hull
variable {X : Type*} {d : X → X → ℝ}

structure Point (d : X → X → ℝ) where
  val : X → ℝ
  compat : ∀ x y, d x y ≤ val x + val y
  tight : ∀ x (e : ℝ), 0 < e → ∃ y, val x + val y < d x y + e

def embed (m : Levels.Metric d) (x : X) : Point d where
  val y := d x y
  compat y z := by rw [m.symm x y]; exact m.tri _ _ _
  tight y e pos := by
    refine ⟨x,?_⟩
    rw [m.diag,m.symm x y,add_zero]
    exact lt_add_of_pos_right _ pos

def signed (p q : Point d) (s : X × X) := d s.1 s.2 - p.val s.1 - q.val s.2
def gap (p q : Point d) := sSup (Set.range (signed p q))

theorem bounded (m : Levels.Metric d) (p q : Point d) (x : X) :
    p.val x + q.val x ∈ upperBounds (Set.range (signed p q)) := by
  rintro _ ⟨⟨a,b⟩,rfl⟩
  simp only [signed]
  linarith only [m.tri a x b,p.compat a x,q.compat x b]

variable [Nonempty X]

theorem achieved (m : Levels.Metric d) (p q : Point d) :
    IsLUB (Set.range (signed p q)) (gap p q) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact isLUB_csSup (Set.range_nonempty _) ⟨_,bounded m p q x⟩

theorem estimate (m : Levels.Metric d) (p q : Point d) (x y : X) :
    d x y ≤ p.val x + gap p q + q.val y := by
  have v : signed p q (x,y) ≤ gap p q := (achieved m p q).1 ⟨_,rfl⟩
  unfold signed at v
  linarith

theorem sup_norm (m : Levels.Metric d) (p q : Point d) :
    IsLUB (Set.range fun x => |p.val x-q.val x|) (gap p q) := by
  constructor
  · rintro _ ⟨x,rfl⟩
    apply abs_sub_le_iff.mpr
    constructor <;> apply le_of_forall_pos_le_add <;> intro e pos
    · obtain ⟨y,h⟩ := p.tight x e pos
      rw [m.symm x y] at h
      linarith only [estimate m p q y x,h]
    obtain ⟨y,h⟩ := q.tight x e pos
    linarith only [estimate m p q x y,h]
  intro t ht
  apply (achieved m p q).2
  rintro _ ⟨⟨x,y⟩,rfl⟩
  have b : |p.val y-q.val y| ≤ t := ht ⟨y,rfl⟩
  simp only [signed]
  linarith only [p.compat x y,(abs_le.mp b).2]

theorem isometry (m : Levels.Metric d) (x y : X) :
    gap (embed m x) (embed m y) = d x y := by
  have u := (achieved m (embed m x) (embed m y)).2 (bounded m _ _ x)
  have v := estimate m (embed m x) (embed m y) x y
  simp only [embed,m.diag,zero_add,add_zero,m.symm y x] at u v
  exact le_antisymm u v

end Hull

end
end SumRank
