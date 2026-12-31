import Light.Refinement

namespace Light
variable {X : Type*} [MetricSpace X]

/-- One round consists of cuts and gaps between them. The last coordinate
is the total cut length. P is the remaining work on each new half. -/
inductive Layer (δ C : ℝ) (P : X → X → ℝ → Prop) : X → X → ℝ → ℝ → Prop where
  | gap {a b : X} {L : ℝ} (l : 0 < L) (short : dist a b ≤ L) : Layer δ C P a b L 0
  | slit {a b x y : X} {S : Set X} {L : ℝ} (l : 0 < L)
      (tr : Chain S (δ * L / (2*C)) x y) (sep : δ * L ≤ dist x y)
      (children : ∀ z ∈ S, P a z (L/2) ∧ P z b (L/2)) : Layer δ C P a b L L
  | append {a z b : X} {A B u v : ℝ}
      (left : Layer δ C P a z A u) (right : Layer δ C P z b B v) :
      Layer δ C P a b (A+B) (u+v)

variable {δ C r L A : ℝ} {P : X → X → ℝ → Prop} {a b : X}

theorem Layer.budget {u : ℝ}
    (ih : ∀ x y s, P x y s → ∃ w, u*s ≤ w ∧ Refined δ C x y s w)
    (h : Layer δ C P a b L A) :
    ∃ w, (1+u)*A ≤ w ∧ Refined δ C a b L w := by
  induction h with
  | gap l short => exact ⟨0, by simp, .edge l short⟩
  | @slit a b x y S L l tr sep children =>
    choose! f hf jf using fun z hz => ih a z (L/2) (children z hz).1
    choose! g hg jg using fun z hz => ih z b (L/2) (children z hz).2
    refine ⟨(1+u)*L, le_rfl, .cut f g l tr sep jf jg ?_⟩
    intro z hz
    linarith [hf z hz, hg z hz]
  | append _ _ l r =>
    obtain ⟨s,hs,ss⟩ := l
    obtain ⟨t,ht,tt⟩ := r
    exact ⟨s+t, by rw [mul_add]; exact add_le_add hs ht, .join ss tt⟩

def Rounds (δ C r : ℝ) : ℕ → X → X → ℝ → Prop
  | 0 => fun a b L => 0 < L ∧ dist a b ≤ L
  | k+1 => fun a b L =>
    ∃ A, r * L ≤ A ∧ Layer δ C (Rounds δ C r k) a b L A

theorem Rounds.budget (hr : 0 ≤ r) (hr' : r ≤ 1) (k : ℕ)
    (h : Rounds δ C r k a b L) :
    ∃ w, (k : ℝ) * r^k * L ≤ w ∧ Refined δ C a b L w := by
  induction k generalizing a b L with
  | zero => exact ⟨0, by simp, .edge h.1 h.2⟩
  | succ k ih =>
    obtain ⟨A,ha,layer⟩ := h
    obtain ⟨w,hw,ref⟩ := layer.budget (u := k*r^k) (fun _ _ _ h => ih h)
    refine ⟨w, le_trans ?_ hw, ref⟩
    have l := ref.positive
    rw [Nat.cast_succ, pow_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ha (show 0 ≤ 1 + k*r^k by positivity))
    have hl := mul_le_mul_of_nonneg_right (pow_le_one₀ hr hr' (n := k)) (mul_nonneg hr l.le)
    linarith

end Light
