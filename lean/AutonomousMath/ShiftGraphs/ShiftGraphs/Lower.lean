import ShiftGraphs.LowerSets
import ShiftGraphs.LowerPhase

/-! # The lower palette bound from the jump relations -/

namespace ShiftGraphs

variable {A : Type} {D : A → A → Prop} {n r C q j : ℕ}

namespace Lower

/-- On one monotone part of the jump relation, all sampled symbols are
distinct. Thus a slide can be detected with the phase refinement. -/
private theorem one_direction (hn : 20 * (r + 1) * (C + r) < n)
    (hj : 1 ≤ j) (jr : j ≤ r) (h : Colors D n r C q)
    (R : A → A → Prop) (step : ∀ a b c, R a b → R b c → R a c)
    (ne : ∀ a b, R a b → a ≠ b) :
    ∃ b : A → Fin (Nat.iterate (fun i : ℕ => 2 ^ i) ((n - 1 + j - 1) / j) (2 * j * q)),
      ∀ x y, Jump D j x y → R x y → b x ≠ b y := by
  let m := (n - 1 + j - 1) / j
  have hjn : j < n := by
    have := Nat.le_mul_of_pos_left (C + r) (show 0 < 20 * (r + 1) by omega)
    omega
  have hlen : n ≤ j * m + 1 := by
    have := Nat.div_add_mod (n - 1 + j - 1) j
    have := Nat.mod_lt (n - 1 + j - 1) hj
    unfold m
    omega
  let F := fun a b => Jump D j a b ∧ R a b
  have mono (x : Word A) (vx : Valid F (m + 1) x) (a b : ℕ) (hab : a < b) (hb : b ≤ m) :
      R (x a) (x b) := by
    induction b with
    | zero => omega
    | succ b ih =>
      have hnext := (vx b (by omega)).2
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hab) with h | h
      · exact h.symm ▸ hnext
      · exact step _ _ _ (ih h (by omega)) hnext
  obtain ⟨f, hf, slide⟩ := interpolate (F := F) hj hjn hlen (fun _ _ he => he.1)
    (fun x vx a b hab hb => ne _ _ (mono x vx a b hab hb))
  obtain ⟨c, hc⟩ := refine_colors hn hj jr h
  have sep : Separates F (m + 1) (c ∘ f) := by
    intro x y vx vy sl _
    exact hc _ _ (hf x vx).2 (slide x y vx vy sl)
  obtain ⟨b, hb⟩ := powersets _ sep
  exact ⟨b, fun x y hxy hR => hb x y ⟨hxy, hR⟩⟩

end Lower

/-- A coloring by bounded monochromatic components gives an ordinary
coloring of every jump graph up to the chosen scale. The two coordinates
handle the increasing and decreasing jumps separately. -/
theorem lower [LinearOrder A] (hn : 20 * (r + 1) * (C + r) < n)
    (hj : 1 ≤ j) (jr : j ≤ r) (h : Colors D n r C q) :
    Proper D j ((Nat.iterate (fun i : ℕ => 2 ^ i) ((n - 1 + j - 1) / j) (2 * j * q)) ^ 2) := by
  obtain ⟨a, ha⟩ := Lower.one_direction hn hj jr h (· < ·)
    (fun _ _ _ x y => x.trans y) (fun _ _ x => x.ne)
  obtain ⟨b, hb⟩ := Lower.one_direction hn hj jr h (· > ·)
    (fun _ _ _ x y => y.trans x) (fun _ _ x => x.ne.symm)
  let P := Nat.iterate (fun i : ℕ => 2 ^ i) ((n - 1 + j - 1) / j) (2 * j * q)
  let e : Fin P × Fin P ≃ Fin (P ^ 2) := Fintype.equivOfCardEq (by simp [pow_two])
  refine ⟨fun x => e (a x, b x), ?_⟩
  intro x y hxy heq
  obtain ⟨h1, h2⟩ := Prod.mk.inj (e.injective heq)
  rcases lt_trichotomy x y with hlt | h | hgt
  · exact (ha x y hxy hlt h1).elim
  · exact h
  · exact (hb x y hxy hgt h2).elim

end ShiftGraphs
