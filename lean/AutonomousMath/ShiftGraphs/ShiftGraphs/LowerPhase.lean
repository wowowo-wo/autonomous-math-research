import ShiftGraphs.LowerWords
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring

/-! # Refining a bounded component coloring by displacement -/

namespace ShiftGraphs.Lower

variable {A : Type} {D : A → A → Prop} {j n r C q l : ℕ}
  {x y : Word A} {d : ℤ}

private theorem no_positive (p : Path D n x x l d) (hx : Distinct j n x)
    (hj : 1 ≤ j) (hroom : 2 * j * l + l < n) (hd : 0 < d) : False := by
  let b := d.toNat
  have hdisp := p.disp
  have hb : b ≤ l := by unfold b; omega
  have hb' : 0 < b := by unfold b; omega
  have hd' : (b : ℤ) = d := Int.toNat_of_nonneg hd.le
  have bound (i : ℕ) (hi : i ≤ j) : j * l + i * b + l < n := by
    have h := Nat.mul_le_mul hi hb
    rw [show 2 * j * l = j * l + j * l by ring] at hroom
    omega
  have repeat_eq (i : ℕ) (hi : i ≤ j) : x (j * l + i * b) = x (j * l) := by
    induction i with
    | zero => simp
    | succ i ih =>
      apply Eq.trans _ (ih (by omega))
      apply p.overlap
      · have := Nat.le_mul_of_pos_left l hj
        omega
      · exact bound _ hi
      · rw [Nat.succ_mul]
        push_cast
        omega
  have he := repeat_eq j le_rfl
  rw [← Nat.mul_add] at he
  apply hx l (l + b) (by omega) _ he.symm
  rw [Nat.mul_add]
  have := bound j le_rfl
  omega

/-- A short closed path cannot impose a nonzero period on the image word.
For positive displacement, repeat its overlap identity `j` times starting
at position `j*l`. For negative displacement, reverse the path first. -/
theorem closed (hn : 20 * (r + 1) * (C + r) < n) (hj : 1 ≤ j) (jr : j ≤ r)
    (hl : l ≤ 2 * C + j) (p : Path D n x x l d) (hx : Distinct j n x) : d = 0 := by
  have hroom : 2 * j * l + l < n := by
    apply lt_of_le_of_lt _ hn
    calc
      _ = (2 * j + 1) * l := by ring
      _ ≤ (10 * (r + 1)) * (2 * (C + r)) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  rcases lt_trichotomy d 0 with h | h | h
  · exact (no_positive p.rev hx hj hroom (by omega)).elim
  · exact h
  · exact (no_positive p hx hj hroom h).elim

/-- The same representative is chosen throughout a monochromatic component.
It need not lie in the image of an interpolated walk. -/
private theorem roots (c : Word A → Fin q) (hc : Good D n r C c) :
    ∃ f : Word A → Word A, (∀ x, Valid D n x → Near D n C x (f x)) ∧
      ∀ x y, Near D n r x y → c x = c y → f x = f y := by
  let T := fun x : Word A => {y | Chain D n r c x y}
  have mem (x : Word A) : (T x).Nonempty := ⟨x, Relation.ReflTransGen.refl⟩
  let pick := fun (S : Set (Word A)) (h : S.Nonempty) => Classical.choose h
  have unique (S U : Set (Word A)) (h : S = U) (hS : S.Nonempty) (hU : U.Nonempty) :
      pick S hS = pick U hU := by subst U; rfl
  refine ⟨fun x => pick (T x) (mem x), ?_, ?_⟩
  · exact fun x vx => hc x _ vx (Classical.choose_spec (mem x))
  · intro x y hxy he
    apply unique
    have p : Chain D n r c x y := Relation.ReflTransGen.single ⟨hxy, he⟩
    have u : Chain D n r c y x := Relation.ReflTransGen.single ⟨hxy.symm, he.symm⟩
    ext z
    exact ⟨fun h => Relation.ReflTransGen.trans u h,
      fun h => Relation.ReflTransGen.trans p h⟩

private def phase (hj : 1 ≤ j) (d : ℤ) : Fin (2 * j) :=
  ⟨(d % ((2 * j : ℕ) : ℤ)).toNat, by
    have h := Int.emod_lt_of_pos d (show 0 < ((2 * j : ℕ) : ℤ) by omega)
    omega⟩

private theorem phase_ne (hj : 1 ≤ j) {a b : ℤ} (h : a - b = j) :
    phase hj a ≠ phase hj b := by
  intro heq
  let m : ℤ := ((2 * j : ℕ) : ℤ)
  have hm : 0 < m := by unfold m; omega
  have hmod : b ≡ a [ZMOD m] := by
    have hh : (a % m).toNat = (b % m).toNat := congrArg Fin.val heq
    change b % m = a % m
    have := Int.emod_nonneg a hm.ne'
    have := Int.emod_nonneg b hm.ne'
    omega
  have hdiv := Int.modEq_iff_dvd.mp hmod
  rw [h] at hdiv
  have := Int.le_of_dvd (by omega) hdiv
  unfold m at this
  omega

/-- A bounded component coloring with `q` colors separates all forward
`j`-slides starting at a word with distinct sampled positions after a
refinement by at most `2*j` phases. -/
theorem refine_colors (hn : 20 * (r + 1) * (C + r) < n) (hj : 1 ≤ j) (jr : j ≤ r)
    (h : Colors D n r C q) :
    ∃ b : Word A → Fin (2 * j * q), ∀ x y, Distinct j n x →
      Path D n x y j (j : ℤ) → b x ≠ b y := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨f, hnear, he⟩ := roots c hc
  have sel (x : Word A) : ∃ a : ℤ, Valid D n x → ∃ l ≤ C, Path D n x (f x) l a := by
    by_cases vx : Valid D n x
    · obtain ⟨l, a, hl, p⟩ := hnear x vx
      exact ⟨a, fun _ => ⟨l, hl, p⟩⟩
    · exact ⟨0, fun h => (vx h).elim⟩
  choose offset path using sel
  let e : Fin (2 * j) × Fin q ≃ Fin (2 * j * q) := Fintype.equivOfCardEq (by simp)
  refine ⟨fun x => e (phase hj (offset x), c x), ?_⟩
  intro x y hx p hxy
  obtain ⟨hp, hcol⟩ := Prod.mk.inj (e.injective hxy)
  have eq := he x y ⟨j, j, jr, p⟩ hcol
  obtain ⟨a, ha, px⟩ := path x p.valid.1
  obtain ⟨b, hb, py⟩ := path y p.valid.2
  rw [eq] at px
  have loop := (p.trans py).trans px.rev
  have hz := closed hn hj jr (by omega) loop hx
  exact phase_ne hj (by omega : offset x - offset y = j) hp

end ShiftGraphs.Lower
