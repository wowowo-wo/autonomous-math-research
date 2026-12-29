import ShiftGraphs.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Range

/-! # Refining a proper coloring at a multiple of the gap -/

namespace ShiftGraphs

variable {A : Type} {D : A → A → Prop} {k B P : ℕ}

private theorem prependJump {a b z : A} {m : ℕ} (hk : 0 < k)
    (p : Jump D k a b) (q : Jump D m b z) : Jump D (k+m) a z := by
  obtain ⟨x, vx, xa, xb⟩ := p
  obtain ⟨y, vy, yb, yz⟩ := q
  let w (i : ℕ) := if i < k then x i else y (i-k)
  have left (i : ℕ) (hi : i ≤ k) : w i = x i := by
    rcases hi.eq_or_lt with rfl | h
    · simp [w, yb, xb]
    · simp [w, h]
  have right (i : ℕ) (hi : k ≤ i) : w i = y (i-k) := ite_eq_right (not_lt.mpr hi)
  refine ⟨w, ?_, (ite_eq_left hk).trans xa, ?_⟩
  · intro i hi
    by_cases h : i < k
    · rw [left i (by omega), left (i+1) (by omega)]
      exact vx i (by omega)
    · rw [right i (by omega), right (i+1) (by omega), Nat.sub_add_comm (by omega)]
      exact vy (i-k) (by omega)
  · rw [right _ (by omega), Nat.add_sub_cancel_left, yz]

variable [LinearOrder A]

/-- A monochromatic increasing chain of directed jumps, indexed by its
starting point and the number of jumps. -/
private inductive Rising (D : A → A → Prop) (k : ℕ) (c : A → Fin P) : A → ℕ → Prop
  | stop (a) : Rising D k c a 0
  | step {a b t} (j : Jump D k a b) (e : c a = c b) (l : a < b)
      (p : Rising D k c b t) : Rising D k c a (t+1)

private theorem endpoint {c : A → Fin P} {a : A} {t : ℕ}
    (hk : 0 < k) (p : Rising D k c a t) :
    ∃ z, Jump D (k*t) a z ∧ c a = c z ∧ a ≤ z ∧ (0 < t → a < z) := by
  induction p with
  | stop a =>
    rw [Nat.mul_zero]
    refine ⟨a, ⟨fun _ => a, ?_, rfl, rfl⟩, rfl, le_rfl, by omega⟩
    intro i hi
    omega
  | @step a b t j e l _ ih =>
    obtain ⟨z, walk, eq, le, _⟩ := ih
    rw [Nat.mul_succ, Nat.add_comm (k*t)]
    have lt := lt_of_lt_of_le l le
    exact ⟨z, prependJump hk j walk, e.trans eq, lt.le, fun _ => lt⟩

private theorem ranks (hk : 0 < k) (hb : 0 < B) (c : A → Fin P)
    (hc : ∀ a b, Jump D (k*B) a b → c a = c b → a = b) :
    ∃ f : A → Fin B, ∀ a b, Jump D k a b → c a = c b → a < b → f b < f a := by
  classical
  let lengths (a : A) := (Finset.range B).filter (Rising D k c a)
  have mem (a : A) (t : ℕ) : t ∈ lengths a ↔ t < B ∧ Rising D k c a t := by
    simp [lengths]
  have ne (a : A) : (lengths a).Nonempty := ⟨0, (mem a 0).mpr ⟨hb, .stop a⟩⟩
  let d (a : A) := (lengths a).max' (ne a)
  have hd (a : A) : d a < B ∧ Rising D k c a (d a) :=
    (mem a _).mp (Finset.max'_mem _ _)
  refine ⟨fun a => ⟨d a, (hd a).1⟩, ?_⟩
  intro a b j e l
  have p := Rising.step j e l (hd b).2
  have shorter : d b + 1 < B := by
    have upper := (hd b).1
    by_contra h
    have eq : d b + 1 = B := by omega
    rw [eq] at p
    obtain ⟨z, walk, color, _, strict⟩ := endpoint hk p
    exact (strict hb).ne (hc a z walk color)
  change d b + 1 ≤ d a
  exact Finset.le_max' _ _ ((mem a _).mpr ⟨shorter, p⟩)

/-- A proper coloring for walks of length `k*B` becomes proper at gap `k`
by recording longest increasing and decreasing monochromatic chains. -/
theorem refine_power {A : Type} [LinearOrder A] {D : A → A → Prop} {k B P : ℕ}
    (hk : 0 < k) (hb : 0 < B) (h : Proper D (k*B) P) : Proper D k (P * B * B) := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨up, hu⟩ := ranks (D := D) hk hb c hc
  obtain ⟨down, hd⟩ := ranks (A := OrderDual A) (D := D) hk hb c hc
  let pack : (Fin P × Fin B) × Fin B ≃ Fin (P * B * B) :=
    Fintype.equivFinOfCardEq (by simp)
  refine ⟨fun a => pack ((c a, up a), down a), ?_⟩
  intro a b j e
  obtain ⟨p, d⟩ := Prod.mk.inj (pack.injective e)
  obtain ⟨c', u⟩ := Prod.mk.inj p
  rcases lt_trichotomy a b with l | eq | l
  · exact ((hu a b j c' l).ne u.symm).elim
  · exact eq
  · exact ((hd a b j c' l).ne d.symm).elim

end ShiftGraphs
