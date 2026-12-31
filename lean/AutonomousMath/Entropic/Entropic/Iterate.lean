import Entropic.Center
import Entropic.TwoStep
import Entropic.Head
namespace Entropic.Regular
open Finset Classical
noncomputable section
variable {X : Type} [Fintype X] (G : Regular X)

def advance (f : X × X → ℝ) : ℕ → X × X → ℝ
  | 0 => f
  | i+1 => G.move (G.move (advance f i))

theorem advance_dir (E : Finset (X × X)) (s b : ℕ) :
    G.advance (G.directed E s) b = G.directed E (s+2*b) := by
  induction b with
  | zero => simp [advance]
  | succ b ih => rw [advance,ih,Nat.mul_succ,← Nat.add_assoc,directed,directed]

variable {f g : X × X → ℝ}

theorem move_le (h : ∀ p, f p ≤ g p) (p) : G.move f p ≤ G.move g p := by
  unfold move
  split
  · exact div_le_div_of_nonneg_right (sum_le_sum fun _ _ => h _) G.qp.le
  exact le_rfl

theorem advance_le (h : ∀ p, f p ≤ g p) (b : ℕ) : ∀ p, G.advance f b p ≤ G.advance g b p := by
  induction b with
  | zero => exact h
  | succ b ih => exact G.move_le (G.move_le ih)

theorem advance_legal (h : G.Legal f) (b : ℕ) : G.Legal (G.advance f b) := by
  cases b with
  | zero => exact h
  | succ b => exact G.move_legal _

theorem advance_mass (h : G.Legal f) (b : ℕ) : mass (G.advance f b) = mass f := by
  induction b with
  | zero => rfl
  | succ b ih => rw [advance,G.move_mass (G.move_legal _),G.move_mass (G.advance_legal h b),ih]

theorem advance_sq (γ : ℝ) (hγ : 0 < γ) (hu : γ ≤ 1)
    (gap : ∀ a : X → ℝ, mass a = 0 →
      ip (G.kernel.act a) (G.kernel.act a) ≤ (1-γ)*ip a a)
    (hs : G.space.Nonempty) (h : G.Legal f) (b : ℕ) :
    let z := G.center (G.advance f b)
    ip z z ≤ (1-γ/8)^b*ip f f := by
  induction b with
  | zero => simpa [advance] using G.center_le hs h
  | succ b ih =>
    dsimp only
    have hh := G.advance_legal h b
    rw [advance,← G.move_centered (G.move_legal _),← G.move_centered hh,pow_succ',mul_assoc]
    exact (G.two_step γ hγ hu gap _ (G.center_legal _) (G.center_zero hs hh)).trans
      (mul_le_mul_of_nonneg_left ih (by linarith))

end
end Entropic.Regular
