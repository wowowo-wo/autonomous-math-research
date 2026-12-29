import ShiftGraphs.Basic

/-! # Displacement of a sequence of slides -/
namespace ShiftGraphs
variable {A : Type} {D : A → A → Prop} {n r l m : ℕ} {x y z : Word A} {d e : ℤ}

theorem Valid.congr (vx : Valid D n x) (h : ∀ i, i < n → x i = y i) : Valid D n y := by
  intro i hi
  rw [← h i (by omega), ← h _ hi]
  exact vx i hi

theorem Path.valid (p : Path D n x y l d) : Valid D n x ∧ Valid D n y := by
  induction p with
  | stay v h => exact ⟨v, v.congr h⟩
  | right _ v _ ih | left _ v _ ih => exact ⟨ih.1, v⟩

theorem Path.disp (p : Path D n x y l d) : -(l:ℤ) ≤ d ∧ d ≤ l := by
  induction p <;> omega

theorem Path.overlap (p : Path D n x y l d) {i k : ℕ} (hi : l ≤ i)
    (hin : i+l < n) (e : (i:ℤ) = k + d) : x i = y k := by
  induction p generalizing k with
  | stay v h =>
    have : i = k := by omega
    subst k
    exact h i (by omega)
  | right p _ s ih =>
    have := p.disp
    exact (ih (k := k+1) (by omega) (by omega) (by omega)).trans (s k (by omega)).symm
  | left p _ s ih =>
    have := p.disp
    rw [ih (k := k-1) (by omega) (by omega) (by omega), s (k-1) (by omega),
        Nat.sub_add_cancel (by omega)]

theorem Path.change (p : Path D n x y l d)
    (h : ∀ i, i < n → y i = z i) : Path D n x z l d := by
  cases p with
  | stay v f => exact .stay v fun i hi => (f i hi).trans (h i hi)
  | right p v s =>
    exact .right p (v.congr h) fun i hi => (h i (by omega)).symm.trans (s i hi)
  | left p v s =>
    exact .left p (v.congr h) fun i hi => (s i hi).trans (h _ hi)

theorem Path.trans (p : Path D n x y l d) (q : Path D n y z m e) :
    Path D n x z (l+m) (d+e) := by
  induction q with
  | stay v h => simpa using p.change h
  | right p v s ih => simpa [add_assoc] using ih.right v s
  | left p v s ih => simpa [add_assoc, sub_eq_add_neg] using ih.left v s

theorem Path.refl (v : Valid D n x) : Path D n x x 0 0 := .stay v fun _ _ => rfl

theorem Path.rev (p : Path D n x y l d) : Path D n y x l (-d) := by
  induction p with
  | stay v h => simpa using (Path.stay (v.congr h) fun i hi => (h i hi).symm)
  | right p v s ih =>
    convert ((Path.refl v).left p.valid.2 s).trans ih using 1 <;> omega
  | left p v s ih =>
    convert ((Path.refl v).right p.valid.2 s).trans ih using 1 <;> omega

theorem Near.refl (vx : Valid D n x) : Near D n r x x := ⟨_, _, Nat.zero_le _, .refl vx⟩
theorem Near.symm (h : Near D n r x y) : Near D n r y x := by
  obtain ⟨_, _, h, p⟩ := h
  exact ⟨_, _, h, p.rev⟩
theorem Near.trans (h : Near D n l x y) (g : Near D n m y z) : Near D n (l+m) x z := by
  obtain ⟨_, _, h, p⟩ := h
  obtain ⟨_, _, g, q⟩ := g
  exact ⟨_, _, Nat.add_le_add h g, p.trans q⟩

end ShiftGraphs
