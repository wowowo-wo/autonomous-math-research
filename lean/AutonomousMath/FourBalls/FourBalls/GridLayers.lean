import FourBalls.GridPoint

/-! # Induction on the sum of the three grid indices -/

namespace FourBalls.Grid
variable {X : Type*} [PseudoMetricSpace X] {a b c d : X}
  {s l E F E' F' h : ℝ} {f : Map X} {q n : ℕ}

private theorem grow {i j k : ℕ} {v : X} (good : Fit a b c d s l E F f i j k v)
    (he : E ≤ E') (hf : F ≤ F') : Fit a b c d s l E' F' f i j k v := by
  obtain ⟨⟨ha,hb,hc,hd⟩,px,py,pz⟩ := good
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact ha.trans (add_le_add_right hf _)
  · exact hb.trans (add_le_add_right hf _)
  · exact hc.trans (add_le_add_right hf _)
  · exact hd.trans (add_le_add_right hf _)
  · exact fun h => (px h).trans (add_le_add_right he _)
  · exact fun h => (py h).trans (add_le_add_right he _)
  · exact fun h => (pz h).trans (add_le_add_right he _)

private theorem extend (tri : Triple X h) (hh : 0 ≤ h)
    (corners : Compatible a b c d (s + 2*h) (s + 2*h) (s + 2*h) (s + 2*h))
    (hl : 0 ≤ l) (side : (q:ℝ)*l = s) (he : 0 ≤ E) (hf : 4*h ≤ F)
    (ee : E+h ≤ E') (ff : F+(E+h) ≤ F') (old : Layer a b c d s l E F q n f) :
    ∃ g, Layer a b c d s l E' F' q (n+1) g := by
  have choosePoint (i j k : ℕ) : ∃ v, (i+j+k ≤ n → v = f i j k) ∧
      (i ≤ q → j ≤ q → k ≤ q → i+j+k ≤ n+1 → Fit a b c d s l E' F' f i j k v) := by
    by_cases fresh : i ≤ q ∧ j ≤ q ∧ k ≤ q ∧ i+j+k = n+1
    · obtain ⟨hi,hj,hk,layer⟩ := fresh
      obtain ⟨v,hit⟩ := point tri hh corners hl side he hf old hi hj hk layer
      exact ⟨v, fun _ => by omega, fun _ _ _ _ => grow hit ee ff⟩
    refine ⟨f i j k, fun _ => rfl, ?_⟩
    intro hi hj hk layer
    exact grow (old i j k hi hj hk (by omega)) (by linarith) (by linarith)
  choose g keep hit using choosePoint
  refine ⟨g, ?_⟩
  intro i j k hi hj hk layer
  have v := hit i j k hi hj hk layer
  refine ⟨v.label, ?_, ?_, ?_⟩
  · intro ip
    rw [keep (i-1) j k (by omega)]
    exact v.px ip
  · intro jp
    rw [keep i (j-1) k (by omega)]
    exact v.py jp
  · intro kp
    rw [keep i j (k-1) (by omega)]
    exact v.pz kp

/-- The edge error grows linearly and the error at the four labels
grows at most quadratically with the level. -/
theorem build (tri : Triple X h) (hh : 0 ≤ h)
    (corners : Compatible a b c d (s + 2*h) (s + 2*h) (s + 2*h) (s + 2*h))
    (hl : 0 ≤ l) (side : (q:ℝ)*l = s) (n : ℕ) :
    ∃ f, Layer a b c d s l (n*h) ((4+(n:ℝ)^2)*h) q n f := by
  induction n with
  | zero =>
    refine ⟨fun _ _ _ => a, ?_⟩
    intro i j k _ _ _ level
    obtain ⟨rfl,rfl,rfl⟩ : i = 0 ∧ j = 0 ∧ k = 0 := by omega
    refine ⟨⟨?_,?_,?_,?_⟩, by simp, by simp, by simp⟩
    · simp; linarith
    · simp; linarith [corners.ab]
    · simp; linarith [corners.ac]
    · simp; linarith [corners.ad]
  | succ n ih =>
    obtain ⟨f,old⟩ := ih
    have hn := mul_nonneg (Nat.cast_nonneg n) hh
    have hn' := mul_nonneg (sq_nonneg (n:ℝ)) hh
    refine extend tri hh corners hl side hn (by linarith only [hn']) ?_ ?_ old
    · rw [Nat.cast_succ]; linarith
    · rw [Nat.cast_succ]; linarith only [hn]

end FourBalls.Grid
