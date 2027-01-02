import Bic.Mixed

/-! # A separated selection gives a block inside the two paths -/
noncomputable section
namespace Bic.Rank

variable {X : Type*} [PseudoMetricSpace X] {a b : ℝ → X}
    {L D ε ρ κ e r : ℝ} {n : ℕ}

/-- All terminals are attained at times in the common domain. -/
def PathBlock (a b : ℝ → X) (L c : ℝ) (n : ℕ) : Prop :=
  ∃ x y : Fin (n+1) → ℝ, (∀ i, x i ∈ Set.Icc 0 L) ∧ (∀ i, y i ∈ Set.Icc 0 L) ∧
    ∃ B : Block (a (x 0)) (b (y 0)) c n, B.left = a ∘ x ∧ B.right = b ∘ y

namespace Grid
variable {W : Idx → ℝ} {i j : Idx}

lemma Chosen.mem (h : Chosen a b L D κ ε ρ i (W i) r) :
    s ρ W i ∈ Set.Icc 0 L ∧ t ρ W i ∈ Set.Icc 0 L := by
  unfold s t
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only [h.shift,h.width,h.margin,h.margin']

lemma Chosen.close_times (h : Chosen a b L D κ ε ρ i (W i) r)
    (g : Chosen a b L D κ ε ρ j (W j) r) (hu : |W i-W j| ≤ r/4) :
    |s ρ W i-s ρ W j| ≤ D/40 ∧ |t ρ W i-t ρ W j| ≤ D/40 := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hu
  unfold s t
  constructor <;> apply abs_le.mpr <;> constructor <;>
    linarith only [h₁,h₂,h.shift,h.width,g.shift,g.width,h.below]

theorem selection (H : Trial a b L D ε ρ κ e) (f : Fin (n+1) → Idx)
    (hh : ∀ i, Chosen a b L D κ ε ρ (f i) (W (f i)) r)
    (hc : ∀ i j, |W (f i)-W (f j)| ≤ r/4)
    (hs : ∀ i j, i < j → offset ρ (f i).2 + 3*r ≤ offset ρ (f j).2) :
    PathBlock a b L (16*ε) n := by
  let x := fun i => s ρ W (f i)
  let y := fun i => t ρ W (f i)
  have hg (i j k) (hij : i < j) (hik : i < k) :=
    (hh i).mixed H (hh j) (hh k) (hc i j) (hc i k) (hs i j hij) (hs i k hik)
  have ht (i j) := (hh i).close_times (hh j) (hc i j)
  have hp := H.eps
  have hd := H.pos
  have he : ε ≤ D/1000 := by
    linarith only [H.toRegime.mesh_small,H.toRegime.eps_small,hd]
  have hl (i j) : dist ((a ∘ x) i) ((a ∘ x) j) ≤ D/32 := by
    exact (H.left.speed _ (hh i).mem.1 _ (hh j).mem.1).trans
      (by linarith only [(ht i j).1,H.smallErr,he,hd])
  have hr (i j) : dist ((b ∘ y) i) ((b ∘ y) j) ≤ D/32 := by
    exact (H.right.speed _ (hh i).mem.2 _ (hh j).mem.2).trans
      (by linarith only [(ht i j).2,H.smallErr,he,hd])
  have hbig : 3*(D/32)+16*ε ≤ dist (a (x 0)) (b (y 0)) :=
    le_trans (by linarith only [he,hd] : 3*(D/32)+16*ε ≤ D/2) (hh 0).height
  -- Recover the weights while retaining the labels of the terminal points.
  obtain ⟨B,hx,hy⟩ := ordered_block (a ∘ x) (b ∘ y) (by positivity : 0 ≤ 16*ε) hg hl hr hbig
  exact ⟨x,y,fun i => (hh i).mem.1,fun i => (hh i).mem.2,B,hx,hy⟩
end Grid
end Bic.Rank
