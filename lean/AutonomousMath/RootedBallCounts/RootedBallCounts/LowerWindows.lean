import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fintype

/-! Local observations of the zero-padded binary blocks in the caterpillar construction. -/

namespace RootedBallCounts.Caterpillar

variable {R p m : ℕ}

/-- The two markers flank a payload of length p. Outside this segment all entries vanish. -/
def segment (w : Fin p → Bool) (u : ℤ) : Bool :=
  if u = 0 ∨ u = (p : ℤ) + 1 then true
  else if h : 1 ≤ u ∧ u ≤ (p : ℤ) then w ⟨u.toNat - 1, by omega⟩
  else false

theorem outside (w : Fin p → Bool) {u : ℤ} (h : u < 0 ∨ (p : ℤ) + 1 < u) :
    segment w u = false := by
  unfold segment
  split
  · omega
  split
  · omega
  rfl

/-- Positions in a block after reserving R zeros on each side.
The remaining length is 7R+p+2. -/
abbrev Slot (R p : ℕ) := Fin (7 * R + p + 2)

private def turn (j : Fin (R+1)) (x : Slot R p) : Slot R p :=
  if h : x.val + j.val < 7 * R + p + 2 then ⟨x.val + j.val, h⟩
  else ⟨x.val + j.val - (7 * R + p + 2), by omega⟩

private theorem turn_inj (j : Fin (R+1)) : Function.Injective (turn (p := p) j) := by
  intro a b h
  apply Fin.ext
  replace h := congrArg Fin.val h
  unfold turn at h
  split at h <;> split at h <;> simp only at h <;> omega

noncomputable def rotate (j : Fin (R+1)) : Equiv.Perm (Slot R p) :=
  Equiv.ofBijective (turn j) (turn_inj j).bijective_of_finite

def bit (w : Fin p → Bool) (j : Fin (R+1)) (x : Slot R p) (k : ℤ) : Bool :=
  segment w ((x.val : ℤ) + k - (3 * (R : ℤ) + j.val))

theorem rotate_window (w : Fin p → Bool) (j : Fin (R+1)) (x : Slot R p)
    {k : ℤ} (hk : -(R : ℤ) ≤ k) (hk' : k ≤ R) :
    bit w j (rotate j x) k = bit w 0 x k := by
  change bit w j (turn j x) k = _
  unfold bit turn
  split
  · congr 1
    simp only [Fin.val_zero]
    omega
  · rw [outside w (by simp only; omega), outside w (by simp only [Fin.val_zero]; omega)]


private theorem starts_le {w v : Fin p → Bool} {j l : Fin (R+1)}
    (h : ∀ x : Slot R p, bit w j x 0 = bit v l x 0) : l.val ≤ j.val := by
  by_contra hn
  specialize h ⟨3*R + j.val, by omega⟩
  unfold bit at h
  simp only at h
  rw [show ((↑(3*R + j.val) : ℤ) + 0 - (3*↑R + ↑j.val)) = 0 by omega,
      outside v (by omega)] at h
  simp [segment] at h

private theorem payload (w : Fin p → Bool) (j : Fin (R+1)) (i : Fin p) :
    bit w j ⟨3*R + j.val + 1 + i.val, by omega⟩ 0 = w i := by
  unfold bit segment
  simp only
  split
  · omega
  split
  · congr 1
    apply Fin.ext
    simp only
    omega
  · omega

abbrev Layout (m R : ℕ) := Equiv.Perm (Fin m) × (Fin m → Fin (R+1))

def signal (words : Fin m → Fin p → Bool) (a : Layout m R)
    (u : Fin m × Slot R p) (k : ℤ) : Bool :=
  bit (words (a.1 u.1)) (a.2 u.1) u.2 k

/-- The oriented string of center bits uniquely determines the choices. -/
theorem signal_injective {words : Fin m → Fin p → Bool} (hw : Function.Injective words) :
    Function.Injective (fun a : Layout m R => fun u => signal words a u 0) := by
  intro a b h
  have hb (i : Fin m) (x : Slot R p) :
      bit (words (a.1 i)) (a.2 i) x 0 = bit (words (b.1 i)) (b.2 i) x 0 :=
    congrFun h (i,x)
  have hj (i : Fin m) : a.2 i = b.2 i :=
    Fin.ext (Nat.le_antisymm (starts_le (fun x => (hb i x).symm)) (starts_le (hb i)))
  refine Prod.ext (Equiv.ext ?_) (funext hj)
  intro i
  apply hw
  funext k
  have hh := hb i ⟨3*R + (b.2 i).val + 1 + k.val, by omega⟩
  rw [hj i, payload, payload] at hh
  exact hh

theorem layout_card (m R : ℕ) :
    Fintype.card (Layout m R) = m.factorial * (R+1)^m := by
  simp [Layout, Fintype.card_perm]

/-- The permutation matches whole windows, not just single letters. -/
theorem common_windows (words : Fin m → Fin p → Bool) (a : Layout m R) :
    ∃ e : Equiv.Perm (Fin m × Slot R p), ∀ u k, -(R : ℤ) ≤ k → k ≤ R →
      signal words a (e u) k = signal words (Equiv.refl _, fun _ => 0) u k := by
  refine ⟨Equiv.prodShear a.1.symm (fun i => rotate (a.2 (a.1.symm i))), ?_⟩
  rintro ⟨i,x⟩ k h h'
  change bit (words (a.1 (a.1.symm i))) (a.2 (a.1.symm i))
    (rotate (a.2 (a.1.symm i)) x) k = bit (words i) 0 x k
  rw [Equiv.apply_symm_apply, rotate_window _ _ _ h h']


variable {L : ℕ}

def width (R p : ℕ) := 9 * R + p + 2

private theorem skip (B i j : ℕ) (h : i < j) : i * B + B ≤ j * B := by
  simpa [Nat.succ_mul] using Nat.mul_le_mul_right B (show i + 1 ≤ j from h)

def place (hl : m * width R p ≤ L) : Fin m × Slot R p ↪ Fin L where
  toFun u := ⟨u.1.val * width R p + R + u.2.val, by
    have hs := skip (width R p) _ _ u.1.isLt
    unfold width at *
    omega⟩
  inj' := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    replace h := congrArg Fin.val h
    simp only at h
    have hij : i = j := by
      rcases lt_trichotomy i.val j.val with h'|h'|h'
      · have hs := skip (width R p) _ _ h'
        unfold width at *
        omega
      · exact Fin.ext h'
      · have hs := skip (width R p) _ _ h'
        unfold width at *
        omega
    subst j
    have hxy : x = y := Fin.ext (by omega)
    rw [hxy]

/-- A marked site is a one of a translated payload or one of its two markers. -/
def marked (words : Fin m → Fin p → Bool) (a : Layout m R) (z : ℤ) : Prop :=
  ∃ i : Fin m, segment (words (a.1 i))
    (z - (↑(i.val * width R p) + 4*(R : ℤ) + (a.2 i).val)) = true

private theorem support {w : Fin p → Bool} {z : ℤ} (h : segment w z = true) :
    0 ≤ z ∧ z ≤ (p : ℤ) + 1 := by
  by_contra hn
  rw [outside w (by omega)] at h
  contradiction

private theorem bounds (hl : m * width R p ≤ L) (u : Fin m × Slot R p)
    {k : ℤ} (h : -(R : ℤ) ≤ k) (h' : k ≤ R) :
    ↑(u.1.val * width R p) ≤ ((place hl u).val : ℤ) + k ∧
    ((place hl u).val : ℤ) + k < ↑(u.1.val * width R p + width R p) := by
  change _ ≤ (↑(u.1.val * width R p + R + u.2.val) : ℤ) + k ∧
    (↑(u.1.val * width R p + R + u.2.val) : ℤ) + k < _
  unfold width
  omega

theorem marked_slot (hl : m * width R p ≤ L) (words : Fin m → Fin p → Bool)
    (a : Layout m R) (u : Fin m × Slot R p) {k : ℤ} (h : -(R : ℤ) ≤ k) (h' : k ≤ R) :
    marked words a ((place hl u).val + k) ↔ signal words a u k = true := by
  have ho : (↑(place hl u).val : ℤ) + k -
      (↑(u.1.val * width R p) + 4*(R : ℤ) + (a.2 u.1).val) =
      (u.2.val : ℤ) + k - (3 * (R : ℤ) + (a.2 u.1).val) := by
    change (↑(u.1.val * width R p + R + u.2.val) : ℤ) + k - _ = _
    omega
  constructor
  · rintro ⟨i,hi⟩
    have hb := bounds hl u h h'
    have hs := support hi
    rcases lt_trichotomy i.val u.1.val with hi'|hi'|hi'
    · have hx := skip (width R p) _ _ hi'
      unfold width at *
      omega
    · rw [Fin.ext hi', ho] at hi
      exact hi
    · have hx := skip (width R p) _ _ hi'
      omega
  · intro hh
    exact ⟨u.1, by rw [ho]; exact hh⟩


private theorem no_mark (hl : m * width R p ≤ L) (words : Fin m → Fin p → Bool)
    (a : Layout m R) (x : Fin L) (hx : x ∉ Set.range (place hl))
    {k : ℤ} (h : -(R : ℤ) ≤ k) (h' : k ≤ R) : ¬marked words a (x.val + k) := by
  rintro ⟨i,hi⟩
  have hs := support hi
  apply hx
  refine ⟨(i, ⟨x.val - (i.val * width R p + R), by omega⟩), Fin.ext ?_⟩
  change i.val * width R p + R + (x.val - (i.val * width R p + R)) = _
  omega

/-- The first coordinate reports truncation at either endpoint of the spine. -/
def window (w : Fin L → Prop) (x : Fin L) (k : ℤ) : Prop × Prop :=
  (0 ≤ (x.val : ℤ) + k ∧ (x.val : ℤ) + k < L,
    ∃ y : Fin L, (y.val : ℤ) = x.val + k ∧ w y)

def spine (L : ℕ) (words : Fin m → Fin p → Bool) (a : Layout m R) : Fin L → Prop :=
  fun x => marked words a x.val

private theorem window_eq (words : Fin m → Fin p → Bool) (a : Layout m R)
    (x : Fin L) (k : ℤ) :
    window (spine L words a) x k =
    ((0 ≤ (x.val : ℤ) + k ∧ (x.val : ℤ) + k < L),
    (0 ≤ (x.val : ℤ) + k ∧ (x.val : ℤ) + k < L) ∧ marked words a (x.val + k)) := by
  refine Prod.ext rfl (propext ?_)
  change (∃ y : Fin L, (y.val : ℤ) = x.val + k ∧ marked words a y.val) ↔ _
  constructor
  · rintro ⟨y,hy,hm⟩
    rw [hy] at hm
    exact ⟨by omega, hm⟩
  · rintro ⟨hh,hm⟩
    refine ⟨⟨((x.val : ℤ) + k).toNat, by omega⟩, ?_, ?_⟩
    · simp only
      omega
    · simpa only [Int.toNat_of_nonneg hh.1] using hm

private theorem window_slot (hl : m * width R p ≤ L) (words : Fin m → Fin p → Bool)
    (a : Layout m R) (u : Fin m × Slot R p)
    {k : ℤ} (h : -(R : ℤ) ≤ k) (h' : k ≤ R) :
    window (spine L words a) (place hl u) k = (True, signal words a u k = true) := by
  have hb := bounds hl u h h'
  have hs := skip (width R p) _ _ u.1.isLt
  have hh : 0 ≤ ((place hl u).val : ℤ) + k ∧ ((place hl u).val : ℤ) + k < L := by omega
  rw [window_eq, marked_slot hl words a u h h', eq_true hh, true_and]

/-- The complete linear windows agree after a permutation of spine vertices,
including the positions next to either endpoint and the trailing zeros. -/
theorem common_spine_windows (hl : m * width R p ≤ L) (words : Fin m → Fin p → Bool)
    (a : Layout m R) :
    ∃ e : Equiv.Perm (Fin L), ∀ x k, -(R : ℤ) ≤ k → k ≤ R →
      window (spine L words a) (e x) k =
        window (spine L words ((Equiv.refl _, fun _ => 0) : Layout m R)) x k := by
  obtain ⟨e,he⟩ := common_windows words a
  refine ⟨e.viaFintypeEmbedding (place hl), ?_⟩
  intro x k h h'
  by_cases hx : x ∈ Set.range (place hl)
  · obtain ⟨u,rfl⟩ := hx
    rw [Equiv.Perm.viaFintypeEmbedding_apply_image, window_slot hl _ _ _ h h',
      window_slot hl _ _ _ h h', he _ _ h h']
  · rw [Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ hx, window_eq, window_eq,
      eq_false (no_mark hl words a x hx h h'), eq_false (no_mark hl words _ x hx h h')]

theorem spine_injective (hl : m * width R p ≤ L) {words : Fin m → Fin p → Bool}
    (hw : Function.Injective words) : Function.Injective (spine L words (R := R)) := by
  intro a b hab
  apply signal_injective hw
  funext u
  have he := congrFun hab (place hl u)
  change marked words a (place hl u).val = marked words b (place hl u).val at he
  have hm (c : Layout m R) := marked_slot hl words c u (k := 0) (by omega) (by omega)
  simp only [add_zero] at hm
  rw [propext (hm a), propext (hm b)] at he
  exact Bool.eq_iff_iff.mpr (Iff.of_eq he)


end RootedBallCounts.Caterpillar
