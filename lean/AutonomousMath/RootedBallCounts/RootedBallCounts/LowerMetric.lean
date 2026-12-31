import RootedBallCounts.LowerWindows

/-! The graph metric of a binary caterpillar, rooted ball transport, and recovery
up to reversal from the unrooted isometry type. -/

namespace RootedBallCounts.Caterpillar

variable {L R : ℕ} {w v : Fin L → Prop}

/-- Every spine position has a vertex of height zero and precisely the marked
positions have a second vertex of height one. -/
abbrev Vertex (w : Fin L → Prop) := {u : Fin L × Fin 2 // u.2.val = 1 → w u.1}

def base (w : Fin L → Prop) (i : Fin L) : Vertex w := ⟨(i,0), by simp⟩

def pos (x : Vertex w) := x.val.1
def ht (x : Vertex w) := x.val.2.val

theorem ext_vertex {x y : Vertex w} (hp : pos x = pos y) (hh : ht x = ht y) : x = y :=
  Subtype.ext (Prod.ext hp (Fin.ext hh))

@[simp] theorem base_pos (i : Fin L) : pos (base w i) = i := rfl
@[simp] theorem base_ht (i : Fin L) : ht (base w i) = 0 := rfl
theorem ht_le (x : Vertex w) : ht x ≤ 1 := by have := x.val.2.isLt; unfold ht; omega

def d (x y : Vertex w) : ℕ :=
  if x = y then 0 else (pos x).val - (pos y).val + ((pos y).val - (pos x).val) + ht x + ht y

@[simp] theorem self_d (x : Vertex w) : d x x = 0 := by simp [d]

theorem symm_d (x y : Vertex w) : d x y = d y x := by
  unfold d
  split
  · subst y; simp
  · split
    · grind
    · omega

theorem tri_d (x y z : Vertex w) : d x z ≤ d x y + d y z := by
  by_cases h : x = y
  · subst y; simp
  by_cases h' : y = z
  · subst z; simp
  unfold d
  rw [ite_eq_right h, ite_eq_right h']
  split <;> omega

theorem coord_bound (x y : Vertex w) :
    -(d x y : ℤ) ≤ ((pos y).val : ℤ) - (pos x).val ∧
    ((pos y).val : ℤ) - (pos x).val ≤ d x y := by
  unfold d
  split
  · subst y; simp
  · omega

/-- A simultaneous shift of spine coordinates. -/
def Shift (k : ℤ) (x : Vertex w) (y : Vertex v) : Prop :=
  ((pos y).val : ℤ) = (pos x).val + k ∧ ht y = ht x

namespace Shift
variable {k : ℤ} {x x' : Vertex w} {y y' : Vertex v}

theorem flip (h : Shift k x y) : Shift (-k) y x := by
  unfold Shift at *
  omega

theorem unique (h : Shift k x y) (h' : Shift k x y') : y = y' := by
  apply ext_vertex
  · apply Fin.ext; unfold Shift at *; omega
  · exact h.2.trans h'.2.symm

theorem isometry (h : Shift k x y) (h' : Shift k x' y') : d y y' = d x x' := by
  by_cases he : x = x'
  · subst x'
    rw [h.unique h', self_d, self_d]
  have hn : y ≠ y' := by
    intro e
    subst y'
    exact he (h.flip.unique h'.flip)
  unfold d
  rw [ite_eq_right hn, ite_eq_right he]
  unfold Shift at *
  omega

end Shift

def Agree (R : ℕ) (w v : Fin L → Prop) (i j : Fin L) : Prop :=
  ∀ k : ℤ, -(R : ℤ) ≤ k → k ≤ R → window w i k = window v j k

theorem Agree.flip {i j : Fin L} (h : Agree R w v i j) : Agree R v w j i :=
  fun k a b => (h k a b).symm

theorem Agree.transport {i j : Fin L} (h : Agree R w v i j) (x : Vertex w)
    (h₁ : -(R : ℤ) ≤ ((pos x).val : ℤ) - i.val)
    (h₂ : ((pos x).val : ℤ) - i.val ≤ R) :
    ∃ y : Vertex v, Shift ((j.val : ℤ) - i.val) x y := by
  let k : ℤ := ((pos x).val : ℤ) - i.val
  have hw := h k h₁ h₂
  have hv : (window v j k).1 := by
    rw [← hw]
    simp only [window]
    unfold k
    omega
  change 0 ≤ (j.val : ℤ) + k ∧ (j.val : ℤ) + k < L at hv
  let l : Fin L := ⟨((j.val : ℤ) + k).toNat, by omega⟩
  have hl : (l.val : ℤ) = j.val + k := Int.toNat_of_nonneg hv.1
  have good : x.val.2.val = 1 → v l := by
    intro hx
    have hm : (window v j k).2 := by
      rw [← hw]
      exact ⟨pos x, by unfold k; omega, x.property hx⟩
    obtain ⟨t,ht',htv⟩ := hm
    have e : t = l := Fin.ext (by omega)
    exact e ▸ htv
  refine ⟨⟨(l, x.val.2), good⟩, ?_, rfl⟩
  change (l.val : ℤ) = (pos x).val + ((j.val : ℤ) - i.val)
  unfold k at hl
  omega


private theorem matching {A B : Type} (H : A → B → Prop)
    (left : ∀ a, ∃ b, H a b) (right : ∀ b, ∃ a, H a b)
    (u : ∀ {a b b'}, H a b → H a b' → b = b')
    (v : ∀ {a a' b}, H a b → H a' b → a = a') :
    ∃ e : A ≃ B, ∀ a, H a (e a) := by
  choose f hf using left
  choose g hg using right
  exact ⟨⟨f, g, fun a => v (hg (f a)) (hf a), fun b => u (hf (g b)) (hg b)⟩, hf⟩

abbrev Ball (R : ℕ) (x : Vertex w) := {a : Vertex w // d x a ≤ R}
def root (R : ℕ) (x : Vertex w) : Ball R x := ⟨x, by simp⟩

def SameBall (R : ℕ) (x : Vertex w) (y : Vertex v) : Prop :=
  ∃ e : Ball R x ≃ Ball R y, e (root R x) = root R y ∧
    ∀ a b, d (e a).val (e b).val = d a.val b.val

def SameDeck (R : ℕ) (w v : Fin L → Prop) : Prop :=
  ∃ e : Vertex w ≃ Vertex v, ∀ x, SameBall R x (e x)

private theorem transfer {x : Vertex w} {y : Vertex v}
    (h : Agree R w v (pos x) (pos y)) (hh : ht y = ht x)
    (a : Ball R x) : ∃ b : Ball R y, Shift ((pos y).val - ((pos x).val : ℤ)) a.val b.val := by
  have hr := a.property
  have hp := coord_bound x a.val
  obtain ⟨b,hb⟩ := h.transport a.val (by omega) (by omega)
  have hc : Shift ((pos y).val - ((pos x).val : ℤ)) x y := ⟨by omega, hh⟩
  exact ⟨⟨b, by rw [hc.isometry hb]; exact hr⟩, hb⟩

theorem same_ball {x : Vertex w} {y : Vertex v}
    (h : Agree R w v (pos x) (pos y)) (hh : ht y = ht x) : SameBall R x y := by
  let k := ((pos y).val : ℤ) - (pos x).val
  have back (b : Ball R y) : ∃ a : Ball R x, Shift k a.val b.val := by
    obtain ⟨a,ha⟩ := transfer h.flip hh.symm b
    refine ⟨a, ?_⟩
    rw [show k = -(((pos x).val : ℤ) - (pos y).val) by unfold k; omega]
    exact ha.flip
  obtain ⟨e,he⟩ := matching (fun (a : Ball R x) (b : Ball R y) => Shift k a.val b.val)
    (transfer h hh) back
    (fun h₁ h₂ => Subtype.ext (h₁.unique h₂))
    (fun h₁ h₂ => Subtype.ext (h₁.flip.unique h₂.flip))
  have hc : Shift k x y := ⟨by unfold k; omega, hh⟩
  exact ⟨e, Subtype.ext ((he (root R x)).unique hc), fun a b => (he a).isometry (he b)⟩


private theorem root_transfer (e : Equiv.Perm (Fin L))
    (h : ∀ i, Agree R w v i (e i)) (x : Vertex w) :
    ∃ y : Vertex v, pos y = e (pos x) ∧ ht y = ht x := by
  obtain ⟨y,hy⟩ := (h (pos x)).transport x (by omega) (by omega)
  exact ⟨y, Fin.ext (by have := hy.1; omega), hy.2⟩

theorem deck_of_windows (e : Equiv.Perm (Fin L)) (h : ∀ i, Agree R w v i (e i)) :
    SameDeck R w v := by
  have back (y : Vertex v) : ∃ x : Vertex w, pos y = e (pos x) ∧ ht y = ht x := by
    have hc (i) : Agree R v w i (e.symm i) := by
      simpa using (h (e.symm i)).flip
    obtain ⟨x,hx,hx'⟩ := root_transfer e.symm hc y
    exact ⟨x, by rw [hx, Equiv.apply_symm_apply], hx'.symm⟩
  obtain ⟨f,hf⟩ := matching (fun (x : Vertex w) (y : Vertex v) =>
    pos y = e (pos x) ∧ ht y = ht x) (root_transfer e h) back
    (fun h₁ h₂ => ext_vertex (h₁.1.trans h₂.1.symm) (h₁.2.trans h₂.2.symm))
    (fun h₁ h₂ => ext_vertex (e.injective (h₁.1.symm.trans h₂.1)) (h₁.2.symm.trans h₂.2))
  refine ⟨f, fun x => same_ball ?_ (hf x).2⟩
  rw [(hf x).1]
  exact h (pos x)

theorem common_deck {m p : ℕ} (hl : m * width R p ≤ L) (words : Fin m → Fin p → Bool)
    (a : Layout m R) :
    SameDeck R (spine L words ((Equiv.refl _, fun _ => 0) : Layout m R)) (spine L words a) := by
  obtain ⟨e,he⟩ := common_spine_windows hl words a
  exact deck_of_windows e fun i k h h' => (he i k h h').symm

end RootedBallCounts.Caterpillar
