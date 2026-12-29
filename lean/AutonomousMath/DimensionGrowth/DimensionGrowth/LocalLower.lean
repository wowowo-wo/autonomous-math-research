import DimensionGrowth.Power
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Choose

/-! The lower bound for deterministic LOCAL color reduction on oriented cycles.
The algorithm may be chosen separately for every cycle size. Identifiers are
a permutation of all n names, and inputs use at most N labels globally. -/

namespace DimensionGrowth.Cycle

variable {n N t c p : ℕ}

/-- Position on a consistently oriented cycle, including the wraparound edge. -/
def pos (hn : 0 < n) (k : ℕ) : Fin n := ⟨k % n, Nat.mod_lt k hn⟩

/-- The labels come from a linearly ordered alphabet of n names.
Listing them with repetition in N slots implies the same bound in every ball. -/
structure Input (hn : 0 < n) (N : ℕ) where
  ids : Equiv.Perm (Fin n)
  labels : Fin n → Fin n
  proper : ∀ k : ℕ, labels (pos hn k) ≠ labels (pos hn (k + 1))
  few : ∃ a : Fin N → Fin n, ∀ v, labels v ∈ Set.range a

/-- The radius-t view centered at a+t, written in forward cyclic order. -/
def view {hn : 0 < n} (t : ℕ) (x : Input hn N) (a : ℕ) :
    Fin (2*t+1) → Fin n × Fin n :=
  fun i => (x.ids (pos hn (a + i.val)), x.labels (pos hn (a + i.val)))

/-- Agreement of views forces agreement of outputs, also across inputs
and across different centers. Only valid inputs need to be handled. -/
def Solvable (hn : 0 < n) (N t c : ℕ) : Prop :=
  ∃ out : Input hn N → Fin n → Fin c,
    (∀ (x y : Input hn N) (a b : ℕ), view t x a = view t y b →
      out x (pos hn (a+t)) = out y (pos hn (b+t))) ∧
    ∀ (x : Input hn N) (k : ℕ), out x (pos hn k) ≠ out x (pos hn (k+1))

private theorem pos_inj {hn : 0 < n} {i j : ℕ} (hi : i < n) (hj : j < n)
    (e : pos hn i = pos hn j) : i = j := by
  have h := congrArg Fin.val e
  change i % n = j % n at h
  rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h

/-- Extend the required prefix by transpositions of identifier values.
No identifier outside the visible block is reused. -/
private theorem extend_prefix (hn : 0 < n) (hpn : p ≤ n)
    (s : ℕ → Fin n) (hs : Rising p s) :
    ∃ π : Equiv.Perm (Fin n), ∀ i, i < p → π (pos hn i) = s i := by
  suffices h : ∀ l : ℕ, l ≤ p →
      ∃ π : Equiv.Perm (Fin n), ∀ i, i < l → π (pos hn i) = s i from h p le_rfl
  intro l
  induction l with
  | zero =>
    intro _
    refine ⟨Equiv.refl _, ?_⟩
    intro i hi
    omega
  | succ l ih =>
    intro hl
    obtain ⟨π, hπ⟩ := ih (by omega)
    refine ⟨π.trans (Equiv.swap (π (pos hn l)) (s l)), ?_⟩
    intro i hi
    change Equiv.swap (π (pos hn l)) (s l) (π (pos hn i)) = s i
    by_cases e : i = l
    · subst i
      exact Equiv.swap_apply_left _ _
    · have il : i < l := by omega
      have a : π (pos hn i) ≠ π (pos hn l) := by
        intro eq
        exact e (pos_inj (by omega) (by omega) (π.injective eq))
      have b : π (pos hn i) ≠ s l := by
        rw [hπ i il]
        exact (hs i l il (by omega)).ne
      rw [Equiv.swap_apply_of_ne_of_ne a b, hπ i il]

private theorem next_mod (hp : 2 ≤ p) (k : ℕ) : k % p ≠ (k+1) % p := by
  have h := Nat.mod_lt k (show 0 < p by omega)
  rw [Nat.add_mod k 1 p, Nat.mod_eq_of_lt (show 1 < p by omega)]
  by_cases small : k % p + 1 < p
  · rw [Nat.mod_eq_of_lt small]
    omega
  · have eq : k % p + 1 = p := by omega
    rw [eq, Nat.mod_self]
    omega

/-- Repeat the first p identifiers as labels around the entire cycle.
The identifiers themselves still form a permutation. -/
def periodic (hn : 0 < n) (hp : 2 ≤ p) (hpn : p ≤ n)
    (hpN : p ≤ N) (hd : p ∣ n) (π : Equiv.Perm (Fin n)) : Input hn N where
  ids := π
  labels v := π (pos hn (v.val % p))
  proper := by
    intro k
    change π (pos hn ((k % n) % p)) ≠ π (pos hn (((k+1) % n) % p))
    rw [Nat.mod_mod_of_dvd k hd, Nat.mod_mod_of_dvd (k+1) hd]
    intro e
    have h : 0 < p := by omega
    exact next_mod hp k (pos_inj ((Nat.mod_lt k h).trans_le hpn)
      ((Nat.mod_lt (k+1) h).trans_le hpn) (π.injective e))
  few := by
    refine ⟨fun i => π (pos hn i.val), fun v => ?_⟩
    exact ⟨⟨v.val % p, (Nat.mod_lt _ (show 0 < p by omega)).trans_le hpN⟩, rfl⟩

private def paired (t : ℕ) (s : ℕ → Fin n) : Fin (2*t+1) → Fin n × Fin n :=
  fun i => (s i.val, s i.val)

/-- Two overlapping radius-t views are realized simultaneously on one cycle. -/
private theorem realize_pair (hn : 0 < n) (hpn : 2*t+2 ≤ n) (hpN : 2*t+2 ≤ N)
    (hd : 2*t+2 ∣ n) (s : ℕ → Fin n) (hs : Rising (2*t+1+1) s) :
    ∃ x : Input hn N, view t x 0 = paired t s ∧ view t x 1 = paired t (tail s) := by
  obtain ⟨π, hπ⟩ := extend_prefix hn hpn s hs
  let x := periodic hn (by omega : 2 ≤ 2*t+2) hpn hpN hd π
  have key (j : ℕ) (hj : j < 2*t+2) :
      (x.ids (pos hn j), x.labels (pos hn j)) = (s j, s j) := by
    change (π (pos hn j), π (pos hn ((j % n) % (2*t+2)))) = _
    rw [Nat.mod_mod_of_dvd j hd, Nat.mod_eq_of_lt hj, hπ j hj]
  refine ⟨x, ?_, ?_⟩
  · funext i
    have hi := i.isLt
    simp only [view, paired, Nat.zero_add]
    exact key i.val (by omega)
  · funext i
    have hi := i.isLt
    simp only [view, paired, tail]
    rw [Nat.add_comm 1 i.val]
    exact key (i.val + 1) (by omega)

/-- A deterministic t-round rule for n vertices gives a proper coloring
of increasing words of length 2t+1, with precisely the original palette. -/
theorem cycle_bound (hn : 0 < n) (hpn : 2*t+2 ≤ n) (hpN : 2*t+2 ≤ N)
    (hd : 2*t+2 ∣ n) (h : Solvable hn N t c) : n ≤ tower c (2*t) := by
  obtain ⟨out, agree, good⟩ := h
  -- Complete the rule arbitrarily on views that never occur.
  have color (w : Fin (2*t+1) → Fin n × Fin n) :
      ∃ b : Fin c, ∀ (x : Input hn N) (a : ℕ), view t x a = w →
        out x (pos hn (a+t)) = b := by
    by_cases occurs : ∃ (y : Input hn N) (j : ℕ), view t y j = w
    · obtain ⟨y, j, hy⟩ := occurs
      exact ⟨out y (pos hn (j+t)), fun x a hx => agree x y a j (hx.trans hy.symm)⟩
    · let y := periodic hn (by omega : 2 ≤ 2*t+2) hpn hpN hd (Equiv.refl _)
      exact ⟨out y (pos hn 0), fun x a hx => (occurs ⟨x, a, hx⟩).elim⟩
  choose paint spec using color
  let f (s : ℕ → Fin n) := paint (paired t s)
  have hl : Local (2*t+1) f := by
    intro s u hsu
    apply congrArg paint
    funext i
    simp only [paired, hsu i.val i.isLt]
  have hp : Proper (2*t+1) f := by
    intro s hs e
    obtain ⟨x, h₀, h₁⟩ := realize_pair hn hpn hpN hd s hs
    have left : out x (pos hn t) = f s := by
      simpa only [Nat.zero_add, f] using spec (paired t s) x 0 h₀
    have right : out x (pos hn (t+1)) = f (tail s) := by
      rw [Nat.add_comm t 1]
      exact spec (paired t (tail s)) x 1 h₁
    exact good x t (left.trans (e.trans right.symm))
  simpa only [Fintype.card_fin] using alphabet_bound (2*t) f hl hp

/-- Proposition 3.4, lower bound. Even when n is known, one fewer
round than floor(N/2) fails for every fixed finite output palette. -/
theorem local_lower (N c : ℕ) (hN : 2 ≤ N) :
    ∃ (n : ℕ) (hn : 0 < n), 2*(N/2) ∣ n ∧ 4*(N/2) < n ∧
      tower c (2*(N/2)-2) < n ∧ ¬ Solvable hn N (N/2-1) c := by
  let p := 2*(N/2)
  let b := tower c (2*(N/2)-2)
  let n := p * (b + 3)
  have hp : 2 ≤ p := by unfold p; omega
  have hb : b ≤ p * b := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right b (show 1 ≤ p by omega)
  have big : b + 3*p ≤ n := by
    unfold n
    rw [Nat.mul_add]
    omega
  have hn : 0 < n := by omega
  have hd : p ∣ n := ⟨b+3, rfl⟩
  have eq : 2*(N/2-1)+2 = p := by unfold p; omega
  refine ⟨n, hn, hd, ?_, ?_, ?_⟩
  · unfold p at big
    omega
  · change b < n
    omega
  · intro rule
    have bound := cycle_bound hn (t := N/2-1) (by omega)
      (by omega : 2*(N/2-1)+2 ≤ N) (by rw [eq]; exact hd) rule
    rw [show 2*(N/2-1) = 2*(N/2)-2 by omega] at bound
    change n ≤ b at bound
    omega

end DimensionGrowth.Cycle
