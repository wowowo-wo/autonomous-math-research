import PlanarHull.Family

/-! # Unit edges for the subdivided square grid

Replace each vertical edge of toll two by two edges with their own
intermediate vertex. Weighted walks expand to unit walks. For the reverse
inequality, extend distances from original vertices to the new vertices.
-/

namespace PlanarHull.Subdivision
noncomputable section

inductive V (w : ℤ → ℕ) where
  | old (p : Pt)
  | mid (x y : ℤ) (h : toll w x y = 2)

variable {w : ℤ → ℕ}

inductive Directed : V w → V w → Prop where
  | east (x y : ℤ) : Directed (.old (x,y)) (.old (x+1,y))
  | north (x y : ℤ) (h : toll w x y = 1) : Directed (.old (x,y)) (.old (x,y+1))
  | lower (x y : ℤ) (h : toll w x y = 2) : Directed (.old (x,y)) (.mid x y h)
  | upper (x y : ℤ) (h : toll w x y = 2) : Directed (.mid x y h) (.old (x,y+1))

def Adj (p q : V w) : Prop := Directed p q ∨ Directed q p

theorem adj_symm {p q : V w} (h : Adj p q) : Adj q p := Or.symm h

private theorem dir_ne {p q : V w} (h : Directed p q) : p ≠ q := by
  cases h <;> simp

theorem adj_ne {p q : V w} (h : Adj p q) : p ≠ q :=
  h.elim dir_ne fun g => (dir_ne g).symm

/-- A path of a given length is a concatenation of unit edges, possibly empty. -/
inductive Path : V w → V w → ℕ → Prop where
  | nil (p : V w) : Path p p 0
  | edge {p q : V w} : Adj p q → Path p q 1
  | join {p q r : V w} {j k : ℕ} : Path p q j → Path q r k → Path p r (j+k)

variable {p q : V w} {k : ℕ}

theorem Path.rev (h : Path p q k) : Path q p k := by
  induction h with
  | nil _ => exact .nil _
  | edge a => exact .edge (adj_symm a)
  | join _ _ a b => rw [Nat.add_comm]; exact b.join a

theorem Path.zero (h : Path p q k) (hk : k = 0) : p = q := by
  induction h with
  | nil _ => rfl
  | edge _ => contradiction
  | join _ _ a b => exact (a (by omega)).trans (b (by omega))

theorem expand {x y : Pt} (h : Walk w x y k) : Path (V.old (w := w) x) (.old y) k := by
  induction h with
  | nil _ => exact .nil _
  | east x y => exact .edge (.inl (.east x y))
  | north x y =>
    have cases : toll w x y = 1 ∨ toll w x y = 2 := by unfold toll; split <;> simp
    rcases cases with h|h
    · rw [h]
      exact .edge (.inl (.north x y h))
    rw [h]
    exact Path.join (j := 1) (k := 1) (.edge (.inl (.lower x y h))) (.edge (.inl (.upper x y h)))
  | rev _ ih => exact ih.rev
  | join _ _ a b => exact a.join b

private theorem anchor (v : V w) :
    ∃ a : Pt, ∃ k : ℕ, Path (.old a) v k ∧ k ≤ 1 := by
  cases v with
  | old a => exact ⟨a,0,.nil _,by decide⟩
  | mid x y h => exact ⟨(x,y),1,.edge (.inl (.lower x y h)),le_rfl⟩

theorem connected (p q : V w) : ∃ k, Path p q k := by
  obtain ⟨a,_,ha,_⟩ := anchor p
  obtain ⟨b,_,hb,_⟩ := anchor q
  exact ⟨_,ha.rev.join ((expand (PlanarHull.shortest w a b)).join hb)⟩

def length (p q : V w) : ℕ := sInf {k : ℕ | Path p q k}

def distance (p q : V w) : ℝ := length p q

theorem shortest (p q : V w) : Path p q (length p q) :=
  Nat.sInf_mem (s := {k | Path p q k}) (connected p q)

theorem Path.upper (h : Path p q k) : length p q ≤ k :=
  Nat.sInf_le (s := {k | Path p q k}) h

theorem metric (w : ℤ → ℕ) : Metric (distance (w := w)) where
  diag a := by
    unfold distance
    rw [Nat.eq_zero_of_le_zero (Path.nil a).upper,Nat.cast_zero]
  sym a b := by
    unfold distance
    exact congrArg Nat.cast (le_antisymm (shortest b a).rev.upper (shortest a b).rev.upper)
  tri a b c := by
    unfold distance
    exact_mod_cast ((shortest a b).join (shortest b c)).upper

theorem zero_iff (p q : V w) : distance p q = 0 ↔ p = q := by
  constructor
  · intro h
    exact (shortest p q).zero (Nat.cast_eq_zero.mp h)
  rintro rfl
  exact (metric w).diag _

theorem near (w : ℤ → ℕ) (v : V w) : ∃ p : Pt, distance (V.old p) v ≤ 1 := by
  obtain ⟨p,_,h,le⟩ := anchor v
  refine ⟨p,?_⟩
  unfold distance
  exact_mod_cast h.upper.trans le

private def label (o : Pt) : V w → ℕ
  | .old p => steps w o p
  | .mid x y _ => min (steps w o (x,y)) (steps w o (x,y+1)) + 1

private theorem old_bound (o : Pt) {a b : Pt} (h : Walk w a b k) :
    steps w o b ≤ steps w o a + k ∧ steps w o a ≤ steps w o b + k :=
  ⟨(steps_triangle w o a b).trans (Nat.add_le_add_left h.upper _),
    (steps_triangle w o b a).trans (Nat.add_le_add_left h.rev.upper _)⟩

private theorem dir_bound (o : Pt) (h : Directed p q) :
    label o q ≤ label o p + 1 ∧ label o p ≤ label o q + 1 := by
  cases h with
  | east x y => exact old_bound o (Walk.east x y)
  | north x y one =>
    have r := old_bound o (Walk.north (w := w) x y)
    rw [one] at r
    exact r
  | lower x y two =>
    have r := old_bound o (Walk.north (w := w) x y)
    rw [two] at r
    simp only [label,min_def]
    split_ifs <;> omega
  | upper x y two =>
    have r := old_bound o (Walk.north (w := w) x y)
    rw [two] at r
    simp only [label,min_def]
    split_ifs <;> omega

private theorem along (o : Pt) (h : Path p q k) : label o q ≤ label o p + k := by
  induction h with
  | nil _ => simp
  | edge a => exact a.elim (fun e => (dir_bound o e).1) fun e => (dir_bound o e).2
  | join _ _ a b => omega

theorem old_length (w : ℤ → ℕ) (p q : Pt) :
    length (V.old (w := w) p) (V.old q) = steps w p q := by
  refine le_antisymm (expand (PlanarHull.shortest w p q)).upper ?_
  have h := along p (shortest (V.old (w := w) p) (V.old q))
  simpa only [label, Nat.eq_zero_of_le_zero (Walk.nil (w := w) p).upper,zero_add] using h

/-- Subdivision preserves every original distance. -/
theorem iso (w : ℤ → ℕ) (p q : Pt) :
    distance (V.old (w := w) p) (V.old q) = dist w p q := by
  rw [distance,old_length,dist]

theorem Path.one (h : Path p q k) (hk : k = 1) : Adj p q := by
  induction h with
  | nil _ => contradiction
  | edge a => exact a
  | join a b ha hb =>
    rcases Nat.eq_zero_or_pos _ with e|e
    · rw [a.zero e]
      exact hb (by omega)
    rw [← b.zero (by omega)]
    exact ha (by omega)

theorem adj_iff (p q : V w) : Adj p q ↔ distance p q = 1 := by
  constructor
  · intro h
    have pos : length p q ≠ 0 := fun h0 => adj_ne h ((shortest p q).zero h0)
    have bound := (Path.edge h).upper
    rw [distance,show length p q = 1 by omega,Nat.cast_one]
  intro h
  unfold distance at h
  exact (shortest p q).one (by exact_mod_cast h)

/-- The original vertices of a ball around an old vertex form a one-net
even after restricting to the ball. -/
theorem within (p : Pt) (v : V w) :
    ∃ q : Pt, dist w q p ≤ distance v (V.old p) ∧ distance (V.old q) v ≤ 1 ∧
      ∀ r, v = V.old r → q = r := by
  cases v with
  | old a =>
    refine ⟨a,(iso w a p).symm.le,?_,fun r eq => by cases eq; rfl⟩
    rw [(metric w).diag]
    norm_num
  | mid x y h =>
    have bd := along p (shortest (V.old p) (V.mid x y h))
    simp only [label,Nat.eq_zero_of_le_zero (Walk.nil (w := w) p).upper,zero_add] at bd
    have lower (q : Pt) (f : steps w p q ≤ length (V.old p) (V.mid x y h)) :
        dist w q p ≤ distance (V.mid x y h) (V.old p) := by
      rw [dist_comm,(metric w).sym,dist,distance]
      exact Nat.cast_le.mpr f
    rcases le_total (steps w p (x,y)) (steps w p (x,y+1)) with a|a
    · exact ⟨(x,y),lower _ (by omega),((adj_iff ..).mp (.inl (.lower x y h))).le,
        fun _ e => by cases e⟩
    exact ⟨(x,y+1),lower _ (by omega),((adj_iff ..).mp (.inr (.upper x y h))).le,
      fun _ e => by cases e⟩

end
end PlanarHull.Subdivision
