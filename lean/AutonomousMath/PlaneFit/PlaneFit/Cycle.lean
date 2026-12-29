import PlaneFit.Parts

/-! Summing signed height differences along a closed walk. -/
namespace PlaneFit
open Real
variable {V : Type*} {r τ : V → V → ℝ} {h : V → ℝ}

private theorem zero_part : Estimate r h τ [] := by
  intro x y p P t _
  cases p
  simp [Peak.extra]

theorem Control.estimate (M : Control r h τ) (l : Edges V) : Estimate r h τ l := by
  suffices ∀ n, ∀ k : Edges V, k.length = n → Estimate r h τ k from @this _ l rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro k e
    by_cases ne : k = []
    · rw [ne]
      exact zero_part
    have pos := total_pos M.pos ne
    rcases midpoint M.pos ne with ⟨a,b,rfl,ha,hb⟩ | ⟨a,b,i,j,rfl,hs⟩
    · have pa : a ≠ [] := by
        intro he
        rw [he,total_nil] at ha
        rw [he] at pos
        linarith only [pos,ha]
      have pb : b ≠ [] := by
        intro he
        rw [he,total_nil] at hb
        rw [he] at pos
        linarith only [pos,hb]
      rw [List.length_append] at e
      have la := List.length_pos_iff.mpr pa
      have lb := List.length_pos_iff.mpr pb
      exact balanced M (@ih a.length (by omega) a rfl) (@ih b.length (by omega) b rfl) ne ha hb
    · rw [List.length_append,List.length_cons] at e
      exact heavy M (@ih a.length (by omega) a rfl) (@ih b.length (by omega) b rfl) i j hs

private theorem cap (M : Control r h τ) {t : ℝ} (ht : 0 ≤ t) (l : Edges V) :
    total (credit r h t) l ≤ 10^9 * total (fee r h) l := by
  induction l with
  | nil => simp
  | cons e l ih =>
    obtain ⟨i,j⟩ := e
    rw [total_cons,total_cons,mul_add]
    exact add_le_add (credit_upper (M.pos i j) ht) ih

theorem Control.closed (M : Control r h τ) {x : V} {l : Edges V} (p : Goes x x l) :
    |total (fun i j => τ i j * (h j - h i)) l| ≤ 10^9 * total (fee r h) l := by
  obtain ⟨P⟩ := peak_exists h x l
  have e := M.estimate l p P _ le_rfl
  rw [sub_self,mul_zero,sub_zero] at e
  exact ((le_add_of_nonneg_right (P.extra_nn (r:=r))).trans e).trans
    (cap M (by positivity) l)

end PlaneFit
