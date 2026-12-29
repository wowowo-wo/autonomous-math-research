import LevelTrees.SmallExtension

/-! # Lower bound at every sufficiently large cardinality -/

namespace LevelTrees
open Upper Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V]

/-- The matching represented by an involution. Fixed points have no demand. -/
def matching (m : V → V) : Edges V := (requests m).filter fun e => e.1 ≠ e.2


def unmatched (m : V → V) : Finset V := univ.filter fun x => x = m x

theorem mem_unmatched {m : V → V} {x : V} : x ∈ unmatched m ↔ x = m x := by
  simp [unmatched]

theorem mem_matching {m : V → V} {e : V × V} :
    e ∈ matching m ↔ e.2 = m e.1 ∧ e.1 ≠ e.2 := by
  rw [matching,mem_filter,requests,mem_image]
  constructor
  · rintro ⟨⟨x,_,rfl⟩,h⟩
    exact ⟨rfl,h⟩
  rintro ⟨h,ne⟩
  exact ⟨⟨e.1,mem_univ _,Prod.ext rfl h.symm⟩,ne⟩

theorem matching_labels {d : Table V} (hd : IsMetric d) {m : V → V}
    (rev : ∀ x, m (m x) = x) {r : V → ℝ} (lab : ∀ x, d x (m x) = r x) :
    Labels d (matching m) r where
  nonneg := (request_labels hd rev lab).nonneg
  bound p hp := (request_labels hd rev lab).bound p (mem_filter.mp hp).1
  tight x hx := by
    have ne : x ≠ m x := by
      intro h
      exact hx.ne ((hd.diag x).symm.trans ((congrArg (d x) h).trans (lab x)))
    exact ⟨m x,.inl (mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ x),ne⟩),lab x⟩

private theorem matching_eq {m : V → V} (ne : ∀ x, x ≠ m x) :
    matching m = requests m := by
  apply filter_true_of_mem
  intro e he
  obtain ⟨x,_,rfl⟩ := mem_image.mp he
  exact ne x

namespace SmallExtension

theorem matching_eq {m : V → V} (ne : ∀ x, x ≠ m x) :
    matching (Option.map m) = imageEdges some (requests m) := by
  ext e
  constructor
  · intro h
    obtain ⟨h,good⟩ := mem_matching.mp h
    obtain ⟨x,y⟩ := e
    change y = Option.map m x at h
    subst y
    cases x with
    | none => exact (good rfl).elim
    | some y => exact mem_image_of_mem (Prod.map some some) (mem_image_of_mem _ (mem_univ y))
  intro h
  obtain ⟨p,hp,rfl⟩ := mem_image.mp h
  obtain ⟨x,_,rfl⟩ := mem_image.mp hp
  exact mem_matching.mpr ⟨rfl,fun h => ne x (Option.some.inj h)⟩

private theorem widen {m n : ℕ} (hm : 166024 ≤ m) (hn : n ≤ m+1) :
    6 * (rounds n:ℝ) ≤ 7 * (rounds m:ℝ) := by
  have lo := rounds_ge m
  have base : 6 ≤ rounds m := by
    by_contra! h
    have below : m ≤ 5^5 :=
      (rounds_cover m).trans ((Nat.pow_le_pow_left (show rounds m ≤ 5 by omega) _).trans
        (Nat.pow_le_pow_right (by decide) (by omega)))
    omega
  have step : rounds n ≤ rounds m + 1 := by
    refine rounds_le (by omega) (hn.trans ?_)
    have big : m < (rounds m + 1) ^ (rounds m + 1) :=
      (rounds_cover m).trans_lt ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans_lt
        (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)))
    exact big
  exact_mod_cast (show 6*rounds n ≤ 7*rounds m by omega)

private theorem gap {m n : ℕ} (hm : 166024 ≤ m) (hn : n ≤ m+1)
    {c f p q : ℝ} (hc : 0 < c) (opt : (rounds m:ℝ) * c ≤ 60 * f)
    (hp : 0 < p) (pot : (rounds m:ℝ) * p ≤ 120 * q) :
    0 < c ∧ (rounds n:ℝ) * c ≤ 70 * f ∧ 0 < p ∧ (rounds n:ℝ) * p ≤ 140 * q := by
  have w := widen hm hn
  refine ⟨hc,?_,hp,?_⟩
  · linarith only [opt,mul_le_mul_of_nonneg_right w hc.le]
  linarith only [pot,mul_le_mul_of_nonneg_right w hp.le]

end SmallExtension

/-- The two instances have the same matching, the same demand distances
and the same unique named MST at each positive threshold. Exactly one
point has no demand when the cardinality is odd. -/
theorem all_sizes_gap (n : ℕ) (large : 166024 ≤ n) :
    ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X) (m : X → X) (d t : Table X) (r : X → ℝ),
      Fintype.card X = n ∧ (∀ x, m (m x) = x) ∧
      (unmatched m).card = n % 2 ∧
      IsMetric d ∧ IsMetric t ∧ (∀ x, d x (m x) = r x) ∧ (∀ x, t x (m x) = r x) ∧
      Labels d (matching m) r ∧ Labels t (matching m) r ∧
      (∀ a, 0 < a → Same d t (level r a)) ∧
      0 < opt d (matching m) ∧
      (rounds n:ℝ) * opt d (matching m) ≤ 70 * opt t (matching m) ∧
      0 < potential d r ∧ (rounds n:ℝ) * potential d r ≤ 140 * potential t r := by
  by_cases ev : Even n
  · obtain ⟨X,hX,m,d,t,r,sz,rev,ne,hd,ht,ld,lt,seen,pos,cmp,pp,pc⟩ :=
      matching_gap n large ev
    refine ⟨X,hX,inferInstance,m,d,t,r,sz,rev,?_,hd,ht,ld,lt,matching_labels hd rev ld,
      matching_labels ht rev lt,seen,?_⟩
    · simp [unmatched,ne,Nat.even_iff.mp ev]
    rw [matching_eq ne]
    exact SmallExtension.gap large (Nat.le_succ _) pos cmp pp pc
  have odd : n % 2 = 1 := by rw [Nat.even_iff] at ev; omega
  have lo : 166024 ≤ n-1 := by omega
  have even : Even (n-1) := Nat.even_iff.mpr (by omega)
  obtain ⟨X,hX,m,d,t,r,sz,rev,ne,hd,ht,ld,lt,seen,pos,cmp,pp,pc⟩ :=
    matching_gap (n-1) lo even
  have : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  have rev' (x : Option X) : Option.map m (Option.map m x) = x := by
    cases x <;> simp [rev]
  have ld' (x : Option X) :
      SmallExtension.extend d x (Option.map m x) = SmallExtension.label r x := by
    cases x <;> first | rfl | exact ld _
  have lt' (x : Option X) :
      SmallExtension.extend t x (Option.map m x) = SmallExtension.label r x := by
    cases x <;> first | rfl | exact lt _
  have hd' := SmallExtension.metric hd
  have ht' := SmallExtension.metric ht
  refine ⟨Option X,inferInstance,inferInstance,Option.map m,SmallExtension.extend d,
    SmallExtension.extend t,SmallExtension.label r,?_,rev',?_,hd',ht',ld',lt',
    matching_labels hd' rev' ld',matching_labels ht' rev' lt',SmallExtension.seen seen,?_⟩
  · rw [Fintype.card_option,sz]
    omega
  · have eq : unmatched (Option.map m) = {none} := by
      ext x
      cases x <;> simp [mem_unmatched,ne]
    rw [eq,card_singleton,odd]
  have hr := (request_labels hd rev ld).nonneg
  rw [SmallExtension.matching_eq ne,SmallExtension.opt_eq hd,SmallExtension.opt_eq ht,
    SmallExtension.potential_eq hd hr,SmallExtension.potential_eq ht hr]
  exact SmallExtension.gap lo (by omega) pos cmp pp pc

end
end LevelTrees
