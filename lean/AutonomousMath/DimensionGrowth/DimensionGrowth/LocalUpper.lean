import DimensionGrowth.Upper

/-! The two truncated path lengths give a radius floor(N/2) reduction.
Only edges joining distinct labels need to be separated. -/

namespace DimensionGrowth.LocalRule

open scoped Classical

variable {S T I : Type*} [MetricSpace S] [MetricSpace T] [LinearOrder I]
  {f : S → I} {g : T → I} {r : ℝ} {q n N : ℕ} {x y : S}

noncomputable def depth (q : ℕ) (r : ℝ) (f : S → I) (x : S) : ℕ :=
  Nat.findGreatest (Descent r f x) q

theorem depth_le : depth q r f x ≤ q :=
  Nat.findGreatest_le q

theorem depth_path : Descent r f x (depth q r f x) :=
  Nat.findGreatest_spec (Nat.zero_le q) ⟨fun _ => x, rfl, fun _ hi => by omega⟩

theorem le_depth (h : Descent r f x n) (hn : n ≤ q) : n ≤ depth q r f x :=
  Nat.le_findGreatest hn h

/-- The other depth counts strictly increasing paths starting at the root. -/
noncomputable def rise (q : ℕ) (r : ℝ) (f : S → I) (x : S) : ℕ :=
  depth q r (OrderDual.toDual ∘ f) x

theorem rise_le : rise q r f x ≤ q := depth_le

theorem rise_path : Descent r (OrderDual.toDual ∘ f) x (rise q r f x) := depth_path

private theorem join {m : ℕ} (a : Descent r (OrderDual.toDual ∘ f) x m)
    (b : Descent r f x n) : ∃ z, Descent r f z (n + m) := by
  induction m generalizing x n with
  | zero => exact ⟨x, b⟩
  | succ m ih =>
    obtain ⟨s, rfl, hs⟩ := a
    have t : Descent r (OrderDual.toDual ∘ f) (s 1) m :=
      ⟨fun i => s (i+1), rfl, fun i hi => hs (i+1) (by omega)⟩
    have d : dist (s 1) (s 0) ≤ r := by rw [dist_comm]; exact (hs 0 (by omega)).1
    have l : f (s 0) < f (s 1) := (hs 0 (by omega)).2
    rw [show n + (m+1) = n+1+m by omega]
    exact ih t (prepend d l b)

private theorem step (d : dist x y ≤ r) (l : f y < f x) (h : depth q r f y < q) :
    depth q r f y < depth q r f x :=
  le_depth (prepend d l depth_path) h

/-- Colors below q record the downward depth. The next q record the upward
depth. Color 2q is used only when both paths reach the cutoff. -/
noncomputable def score (q : ℕ) (r : ℝ) (f : S → I) (x : S) : ℕ :=
  if depth q r f x < q then depth q r f x else q + rise q r f x

variable (hr : 0 ≤ r)
  (cap : ∀ a, ∃ g : Fin N → I, ∀ b, dist a b ≤ (↑((N+1)/2 : ℕ) : ℝ)*r →
    f b ∈ Set.range g)

include hr cap in
theorem score_lt (x : S) : score (N/2) r f x < N := by
  obtain ⟨z, hz⟩ := join (rise_path (q := N/2) (r := r) (f := f) (x := x))
    (depth_path (q := N/2))
  have h := descent_bound hr cap hz
  unfold score
  split <;> omega

include hr cap in
theorem score_ne (d : dist x y ≤ r) (l : f x < f y) :
    score (N/2) r f x ≠ score (N/2) r f y := by
  have d' : dist y x ≤ r := by rw [dist_comm]; exact d
  have a := step (q := N/2) d' l
  have b : rise (N/2) r f y < N/2 → rise (N/2) r f y < rise (N/2) r f x :=
    step (q := N/2) (f := OrderDual.toDual ∘ f) d l
  obtain ⟨z, hz⟩ := join (rise_path (q := N/2) (r := r) (f := f) (x := y))
    (prepend d' l (depth_path (q := N/2)))
  have h := descent_bound hr cap hz
  unfold score
  split_ifs <;> omega

/-- The label cap certifies the palette size but does not enter the rule. -/
noncomputable def color (hr : 0 ≤ r)
    (cap : ∀ a, ∃ g : Fin N → I, ∀ b, dist a b ≤ (↑((N+1)/2 : ℕ) : ℝ)*r →
      f b ∈ Set.range g) (x : S) : Fin N :=
  ⟨score (N/2) r f x, score_lt hr cap x⟩

theorem local_upper (d : dist x y ≤ r) (ne : f x ≠ f y) :
    color hr cap x ≠ color hr cap y := by
  intro eq
  have h : score (N/2) r f x = score (N/2) r f y := congrArg Fin.val eq
  rcases lt_or_gt_of_ne ne with l | l
  · exact score_ne hr cap d l h
  · exact score_ne hr cap (by rw [dist_comm]; exact d) l h.symm

theorem color_bounded {D : ℝ} (diam : ∀ x y, f x = f y → dist x y ≤ D) :
    BoundedColoring r D (color hr cap) := by
  intro a b h
  apply diam
  induction h with
  | refl => rfl
  | @tail u v _ h ih =>
    exact ih.trans (by_contra fun ne => local_upper hr cap h.1 ne h.2)

variable {z : T}

private theorem depth_eq (paths : ∀ n ≤ q, Descent r f x n ↔ Descent r g z n) :
    depth q r f x = depth q r g z :=
  le_antisymm (le_depth ((paths _ depth_le).mp depth_path) depth_le)
    (le_depth ((paths _ depth_le).mpr depth_path) depth_le)

/-- No path queries beyond q are used, even when the two spaces differ. -/
theorem score_local
    (falling : ∀ n ≤ q, Descent r f x n ↔ Descent r g z n)
    (rising : ∀ n ≤ q, Descent r (OrderDual.toDual ∘ f) x n ↔
      Descent r (OrderDual.toDual ∘ g) z n) :
    score q r f x = score q r g z := by
  unfold score rise
  rw [depth_eq falling, depth_eq rising]

/-- Rooted label- and step-preserving map, with conditions only on the
closed ball of radius q*r. No inverse or global continuity is required. -/
structure BallMap (q : ℕ) (r : ℝ) (f : S → I) (x : S) (g : T → I) (z : T) where
  toFun : S → T
  root : toFun x = z
  label : ∀ u, dist x u ≤ q*r → g (toFun u) = f u
  edge : ∀ u v, dist x u ≤ q*r → dist x v ≤ q*r → dist u v ≤ r →
    dist (toFun u) (toFun v) ≤ r

def BallMap.dual (p : BallMap q r f x g z) :
    BallMap q r (OrderDual.toDual ∘ f) x (OrderDual.toDual ∘ g) z :=
  ⟨p.toFun, p.root, fun u hu => congrArg OrderDual.toDual (p.label u hu), p.edge⟩

include hr in
theorem BallMap.path (p : BallMap q r f x g z) (hn : n ≤ q) (h : Descent r f x n) :
    Descent r g z n := by
  obtain ⟨s, hs, hstep⟩ := h
  have bound (i : ℕ) (hi : i ≤ n) : dist x (s i) ≤ (i : ℝ)*r := by
    induction i with
    | zero => simp [hs]
    | succ i ih =>
      have d := (hstep i (by omega)).1
      have t := dist_triangle x (s i) (s (i+1))
      push_cast
      linarith [ih (by omega)]
  have mem (i : ℕ) (hi : i ≤ n) : dist x (s i) ≤ (q : ℝ)*r :=
    (bound i hi).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hi.trans hn)) hr)
  refine ⟨p.toFun ∘ s, (congrArg p.toFun hs).trans p.root, ?_⟩
  intro i hi
  have hu := mem i hi.le
  have hv := mem (i+1) hi
  refine ⟨p.edge _ _ hu hv (hstep i hi).1, ?_⟩
  simp only [Function.comp_apply, p.label _ hv, p.label _ hu]
  exact (hstep i hi).2

/-- A labeled ball isomorphism suffices, and in fact maps both ways suffice. -/
theorem color_local
    (cap' : ∀ a, ∃ l : Fin N → I, ∀ b, dist a b ≤ (↑((N+1)/2 : ℕ) : ℝ)*r →
      g b ∈ Set.range l)
    (p : BallMap (N/2) r f x g z) (t : BallMap (N/2) r g z f x) :
    color hr cap x = color hr cap' z := by
  apply Fin.ext
  exact score_local (q := N/2) (r := r) (f := f) (x := x) (g := g) (z := z)
    (fun _ hn => ⟨p.path hr hn, t.path hr hn⟩)
    (fun _ hn => ⟨p.dual.path hr hn, t.dual.path hr hn⟩)

end DimensionGrowth.LocalRule
