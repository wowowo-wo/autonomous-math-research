import Rips.Pivot

namespace Rips
open Finset Classical
noncomputable section

variable {X : Type} [Fintype X]

def score (d : X → ℤ) (a : X → ℕ) (x : X) : ℤ := a x + d x

def promote (k : ℕ) (a l : X → ℕ) (x : X) := a x + l x * (k+1)

structure Code (d : X → ℤ) (k h : ℕ) (a l : X → ℕ) (S : Finset X) : Prop where
  size : S.card = h
  sub : S ⊆ near (score d a) k
  top : ∃ z ∉ S, ∀ x, score d a x ≤ score d a z
  pos : ∀ x ∈ S, 0 < l x
  zero : ∀ x ∉ S, l x = 0

variable {d : X → ℤ} {k h : ℕ} {a l b m : X → ℕ} {S T : Finset X}

theorem Code.lead' (ha : Code d k h a l S) : lead (score d (promote k a l)) S := by
  convert shift_lead _ _ ha.sub l ha.pos ha.zero using 1
  ext x
  simp [score,promote,add_right_comm]

theorem Code.unique (ha : Code d k h a l S) (hb : Code d k h b m T)
    (e : promote k a l = promote k b m) : a = b ∧ l = m := by
  have hs := ha.lead'
  rw [e] at hs
  have st := unique_lead _ hs hb.lead' (ha.size.trans hb.size.symm)
  subst T
  have ez (x : X) (hx : x ∉ S) : a x = b x := by
    simpa [promote,ha.zero x hx,hb.zero x hx] using congrFun e x
  obtain ⟨z,hz,mz⟩ := ha.top
  obtain ⟨t,ht,mt⟩ := hb.top
  have eq : score d a z = score d b t := by
    have e1 := mz t
    have e2 := mt z
    unfold score at e1 e2 ⊢
    rw [ez t ht] at e1
    rw [← ez z hz] at e2
    exact le_antisymm e2 e1
  have u (x : X) : l x = m x := by
    by_cases hx : x ∈ S
    · have e1 := (mem_filter.mp (ha.sub hx)).2 z
      have e2 := (mem_filter.mp (hb.sub hx)).2 t
      have e3 := mz x
      have e4 := mt x
      have e5 := congrFun e x
      unfold promote at e5
      unfold score at e1 e2 e3 e4 eq
      rcases lt_trichotomy (l x) (m x) with h|h|h
      · have g := Nat.mul_le_mul_right (k+1) (show l x + 1 ≤ m x from h)
        rw [Nat.add_mul,one_mul] at g
        omega
      · exact h
      have g := Nat.mul_le_mul_right (k+1) (show m x + 1 ≤ l x from h)
      rw [Nat.add_mul,one_mul] at g
      omega
    rw [ha.zero x hx,hb.zero x hx]
  exact ⟨funext fun x => Nat.add_right_cancel (by simpa only [promote,u x] using congrFun e x),
    funext u⟩

end
end Rips
