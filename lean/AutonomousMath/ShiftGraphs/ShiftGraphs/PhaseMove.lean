import ShiftGraphs.Phase

/-! # Transfer of periodic extensions across a short path -/

namespace ShiftGraphs

variable {A : Type} {D : A → A → Prop} {n M b s l : ℕ} {x y : Word A} {d : ℤ}

/-- Extend the central interval of agreement maximally at each end. -/
theorem phase_exists (hn : 2 * M < n) (h : Periodic n M b x) :
    Nonempty (Phase n M b x) := by
  classical
  obtain ⟨z, p, pos, bound, per, hmid⟩ := h
  have h₁ : ∃ L, Align x z n L M := ⟨M, hmid⟩
  let L := Nat.find h₁
  have hl : L ≤ M := Nat.find_min' h₁ hmid
  have hleft : Align x z n L M := Nat.find_spec h₁
  have h₂ : ∃ R, Align x z n L R := ⟨M, hleft⟩
  let R := Nat.find h₂
  have hr : R ≤ M := Nat.find_min' h₂ hleft
  have halign : Align x z n L R := Nat.find_spec h₂
  refine ⟨⟨z, p, pos, bound, per, L, R, hl, hr, halign, ?_, ?_⟩⟩
  · intro hpos eq
    apply Nat.find_min h₁ (show L - 1 < L by omega)
    intro i hi hin
    by_cases old : L ≤ i
    · exact hleft i old hin
    · rw [show (i : ℤ) = L - 1 by omega, show i = L - 1 by omega]
      exact eq
  · intro hpos eq
    apply Nat.find_min h₂ (show R - 1 < R by omega)
    intro i hi hin
    by_cases old : i + R < n
    · exact halign i hi old
    · rw [show (i : ℤ) = (n : ℤ) - R by omega, show i = n - R by omega]
      exact eq

variable {z : ℤ → A} {p : ℕ}

private theorem Period.multiple (h : Period z p) (i m : ℤ) : z (i + p * m) = z i := by
  induction m using Int.induction_on with
  | zero => rw [Int.mul_zero, Int.add_zero]
  | succ k ih =>
    rw [Int.mul_add, Int.mul_one, ← Int.add_assoc, h, ih]
  | pred k ih =>
    rw [Int.mul_sub, Int.mul_one, ← Int.add_sub_assoc]
    exact (h (i + p * (-(k : ℤ)) - p)).symm.trans (by rw [Int.sub_add_cancel, ih])

theorem Period.offset (h : Period z p) (hp : 1 ≤ p) (d : ℤ) :
    ∃ k : ℕ, k < p ∧ ∀ i : ℤ, z (i + d) = z (i + k) := by
  have hn := Int.emod_nonneg d (show (p : ℤ) ≠ 0 by omega)
  have hb := Int.emod_lt_of_pos d (show 0 < (p : ℤ) by omega)
  refine ⟨(d % p).toNat, by omega, fun i => ?_⟩
  rw [Int.toNat_of_nonneg hn]
  have he := h.multiple (i + d % p) (d / p)
  rwa [Int.add_assoc, Int.emod_add_mul_ediv] at he

private theorem Period.mul (h : Period z p) (q : ℕ) : Period z (p * q) := by
  intro i
  rw [Int.natCast_mul]
  exact h.multiple i q

/-- Compare the two extensions on a full common period inside the overlap. -/
private theorem phase_agree (hn : 2 * M + 4 * s + b * b < n)
    (u : Phase n M b x) (v : Phase n M b y) (hp : Path D n x y l d) (hl : l ≤ s) :
    ∀ i : ℤ, v.z i = u.z (i + d) := by
  let pair (i : ℤ) := (v.z i, u.z (i + d))
  have per : Period pair (v.p * u.p) := by
    intro i
    apply Prod.ext
    · exact v.per.mul u.p i
    · change u.z (i + ↑(v.p * u.p) + d) = u.z (i + d)
      rw [Int.add_right_comm, Nat.mul_comm v.p]
      exact u.per.mul v.p (i + d)
  have pos : 1 ≤ v.p * u.p := Nat.mul_pos v.pos u.pos
  have bound := Nat.mul_le_mul v.bound u.bound
  let t := M + 2 * s
  intro i
  obtain ⟨k, hk, shift⟩ := per.offset pos (i - t)
  have e : pair i = pair (t + k : ℕ) := by
    rw [Int.natCast_add, ← shift, show (t : ℤ) + (i - t) = i by omega]
  change (pair i).1 = (pair i).2
  rw [e]
  change v.z ↑(t + k) = u.z (↑(t + k) + d)
  let j := ((t : ℤ) + k + d).toNat
  have := hp.disp
  have hj : (j : ℤ) = ↑(t + k) + d := by unfold j t; omega
  have hy := v.aligned (t + k) (by have := v.hL; unfold t; omega)
    (by have := v.hR; unfold t; omega)
  have hx := u.aligned j (by have := u.hL; unfold t at *; omega)
    (by have := u.hR; unfold t at *; omega)
  rw [← hj, ← hx, ← hy]
  exact (hp.overlap (by unfold t at *; omega) (by unfold t at *; omega) hj).symm

/-- A mismatch farther than the path length from an endpoint is still visible
in the overlap. Its translated location must be the first mismatch in the
other word, since any closer one would itself lie in the overlap. -/
private theorem phase_edges (hn : 2 * M + 4 * s < n)
    (u : Phase n M b x) (v : Phase n M b y) (hp : Path D n x y l d) (hl : l ≤ s)
    (agree : ∀ i : ℤ, v.z i = u.z (i + d)) :
    (s < u.L → (u.L : ℤ) = v.L + d) ∧ (s < u.R → (u.R : ℤ) + d = v.R) := by
  have match_iff (i k : ℕ) (hi : l ≤ i) (hin : i + l < n) (he : (i : ℤ) = k + d) :
      x i = u.z i ↔ y k = v.z k := by
    rw [hp.overlap hi hin he, agree, he]
  have hd := hp.disp
  have lu := u.hL
  have ru := u.hR
  have lv := v.hL
  have rv := v.hR
  constructor
  · intro hL
    rcases lt_trichotomy (u.L : ℤ) (v.L + d) with h | h | h
    · let i := ((v.L : ℤ) - 1 + d).toNat
      have he : (i : ℤ) = ↑(v.L - 1) + d := by unfold i; omega
      exfalso
      apply v.left (by omega)
      rw [show (v.L : ℤ) - 1 = ↑(v.L - 1) by omega]
      exact (match_iff i (v.L - 1) (by omega) (by omega) he).mp
        (u.aligned i (by omega) (by omega))
    · exact h
    · let k := ((u.L : ℤ) - 1 - d).toNat
      have he : ((u.L - 1 : ℕ) : ℤ) = k + d := by unfold k; omega
      exfalso
      apply u.left (by omega)
      rw [show (u.L : ℤ) - 1 = ↑(u.L - 1) by omega]
      exact (match_iff (u.L - 1) k (by omega) (by omega) he).mpr
        (v.aligned k (by omega) (by omega))
  · intro hR
    rcases lt_trichotomy ((u.R : ℤ) + d) v.R with h | h | h
    · let i := ((n : ℤ) - v.R + d).toNat
      have he : (i : ℤ) = ↑(n - v.R) + d := by unfold i; omega
      exfalso
      apply v.right (by omega)
      rw [← Int.natCast_sub (show v.R ≤ n by omega)]
      exact (match_iff i (n - v.R) (by omega) (by omega) he).mp
        (u.aligned i (by omega) (by omega))
    · exact h
    · let k := ((n : ℤ) - u.R - d).toNat
      have he : ((n - u.R : ℕ) : ℤ) = k + d := by unfold k; omega
      exfalso
      apply u.right (by omega)
      rw [← Int.natCast_sub (show u.R ≤ n by omega)]
      exact (match_iff (n - u.R) k (by omega) (by omega) he).mpr
        (v.aligned k (by omega) (by omega))

theorem phase_move (hn : 2 * M + 4 * s + b * b < n)
    (u : Phase n M b x) (v : Phase n M b y) (hp : Path D n x y l d) (hl : l ≤ s) :
    (∀ i : ℤ, v.z i = u.z (i + d)) ∧
    (((u.L : ℤ) = v.L + d) ∨ (u.L ≤ s ∧ v.L ≤ s)) ∧
    (((u.R : ℤ) + d = v.R) ∨ (u.R ≤ s ∧ v.R ≤ s)) := by
  have h := phase_agree hn u v hp hl
  have hn' : 2 * M + 4 * s < n := by omega
  obtain ⟨lu, ru⟩ := phase_edges hn' u v hp hl h
  obtain ⟨lv, rv⟩ := phase_edges hn' v u hp.rev hl (fun i => by
    rw [h, show i + -d + d = i by omega])
  exact ⟨h, by omega, by omega⟩

end ShiftGraphs
