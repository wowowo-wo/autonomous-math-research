import Bic.Matching
import Mathlib.Data.Fin.Tuple.Basic

/-! # Adjoining a tight pair at a smaller scale -/
noncomputable section
namespace Bic.Rank

variable {X : Type*} [PseudoMetricSpace X] {x y : X} {s t : ℝ} {m : ℕ}

/-- The first pair stays fixed as the other pairs are adjoined. -/
structure Block (x y : X) (s : ℝ) (m : ℕ) where
  left : Fin (m+1) → X
  right : Fin (m+1) → X
  p : Fin (m+1) → ℝ
  q : Fin (m+1) → ℝ
  fst : left 0 = x
  snd : right 0 = y
  exactPair : ∀ i, dist (left i) (right i) = p i + q i
  across : ∀ i j, i ≠ j → dist (left i) (right j) + s ≤ p i + q j
  sameL : ∀ i j, dist (left i) (left j) + s ≤ p i + p j
  sameR : ∀ i j, dist (right i) (right j) + s ≤ q i + q j

def Block.start (h : s ≤ dist x y) : Block x y s 0 where
  left := fun _ => x
  right := fun _ => y
  p := fun _ => dist x y / 2
  q := fun _ => dist x y / 2
  fst := rfl
  snd := rfl
  exactPair := by intro i; ring
  across := fun i j h => False.elim (h (by omega))
  sameL := by intro i j; simp only [dist_self]; linarith
  sameR := by intro i j; simp only [dist_self]; linarith

theorem Block.impossible {δ : ℝ} (B : Block x y s m)
    (h : JL X (m+1) δ) (hd : 0 ≤ δ) (hs : 2*δ < s) : False := by
  refine forbid_pairs h hd B.left B.right B.p B.q B.exactPair ?_ ?_ ?_
  · intro i j hij; linarith only [B.across i j hij, hs]
  · intro i j; linarith only [B.sameL i j, hs]
  · intro i j; linarith only [B.sameR i j, hs]

/-- Add the new pair at index zero, then swap indices zero and one. -/
def Block.grow (B : Block x y s m) {a b : X}
    (ht : 0 ≤ t) (hsize : 4*t ≤ s)
    (ha : 4 * dist a x ≤ s) (hb : 4 * dist b y ≤ s)
    (hg : 2*t ≤ dist a b + dist x y - dist a y - dist x b) :
    Block x y t (m+1) := by
  let gap := (dist a b + dist x y - dist a y - dist x b) / 2
  let u := dist a y - B.q 0 + gap
  let v := dist x b - B.p 0 + gap
  have h₀ : dist x y = B.p 0 + B.q 0 := by
    simpa only [B.fst, B.snd] using B.exactPair 0
  have he : dist a b = u + v := by unfold u v gap; linarith
  have hgap : t ≤ gap := by unfold gap; linarith
  have hu : B.p 0 ≤ u + dist a x := by
    unfold u; linarith only [dist_triangle_left x y a, h₀, hgap, ht]
  have hv : B.q 0 ≤ v + dist b y := by
    unfold v; linarith only [dist_triangle x b y, h₀, hgap, ht]
  have hl (i) : dist a (B.left i) + t ≤ u + B.p i := by
    have h := B.sameL 0 i
    rw [B.fst] at h
    linarith only [h, hu, dist_triangle a x (B.left i), ha, hsize, ht]
  have hr (i) : dist b (B.right i) + t ≤ v + B.q i := by
    have h := B.sameR 0 i
    rw [B.snd] at h
    linarith only [h, hv, dist_triangle b y (B.right i), hb, hsize, ht]
  have hl' (i) : dist a (B.right i) + t ≤ u + B.q i := by
    by_cases hi : i = 0
    · subst i; rw [B.snd]; unfold u; linarith
    have h := B.across 0 i (Ne.symm hi)
    rw [B.fst] at h
    linarith only [h, hu, dist_triangle a x (B.right i), ha, hsize, ht]
  have hr' (i) : dist (B.left i) b + t ≤ B.p i + v := by
    by_cases hi : i = 0
    · subst i; rw [B.fst]; unfold v; linarith
    have h := B.across i 0 hi
    rw [B.snd] at h
    linarith only [h, hv, dist_triangle_right (B.left i) b y, hb, hsize, ht]
  let τ : Equiv.Perm (Fin (m+2)) := Equiv.swap 0 (Fin.succ 0)
  refine ⟨Fin.cons a B.left ∘ τ, Fin.cons b B.right ∘ τ,
    Fin.cons u B.p ∘ τ, Fin.cons v B.q ∘ τ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [τ, B.fst]
  · simp [τ, B.snd]
  · intro i
    simp only [Function.comp_apply]
    induction τ i using Fin.cases with
    | zero => simpa using he
    | succ i => simpa using B.exactPair i
  · intro i j hij
    have hn := τ.injective.ne hij
    simp only [Function.comp_apply]
    generalize τ i = l at hn ⊢
    generalize τ j = r at hn ⊢
    cases l using Fin.cases <;> cases r using Fin.cases <;> simp at hn ⊢
    · apply hl'
    · apply hr'
    · exact (add_le_add le_rfl (by linarith : t ≤ s)).trans (B.across _ _ hn)
  · intro i j
    simp only [Function.comp_apply]
    generalize τ i = l
    generalize τ j = r
    cases l using Fin.cases <;> cases r using Fin.cases <;> simp
    · have h := B.sameL 0 0
      rw [dist_self] at h
      linarith only [hu, h, hsize, ht, ha]
    · apply hl
    · rw [dist_comm, add_comm _ u]; apply hl
    · exact (add_le_add le_rfl (by linarith : t ≤ s)).trans (B.sameL _ _)
  · intro i j
    simp only [Function.comp_apply]
    generalize τ i = l
    generalize τ j = r
    cases l using Fin.cases <;> cases r using Fin.cases <;> simp
    · have h := B.sameR 0 0
      rw [dist_self] at h
      linarith only [hv, h, hsize, ht, hb]
    · apply hr
    · rw [dist_comm, add_comm _ v]; apply hr
    · exact (add_le_add le_rfl (by linarith : t ≤ s)).trans (B.sameR _ _)

end Bic.Rank
