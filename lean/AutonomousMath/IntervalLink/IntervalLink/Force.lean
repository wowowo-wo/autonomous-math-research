import IntervalLink.Level

/-! # Every designated move is indispensable at stretch two -/
namespace IntervalLink.Word
open Finset

variable {L d M : ℕ} {x y u v : Word L d M} {a : Fin (2*d) → ℕ}
  {l : Fin L} {s t : Fin (2*d)} {z : Coeff L d}

theorem isolated (h : Diff a x y (unitStep l s)) (hu : u ∈ Set.Icc x y)
    (hv : v ∈ Set.Icc x y) (g : Diff a u v (unitStep l t)) (ht : s ≤ t) :
    x = u ∧ y = v := by
  have eq : s = t := by
    have lft := letter_le hu.1 (between hu (letter_prefix h))
    have rgt := letter_le hv.2 (l := l) (fun i hi =>
      (between hv (letter_prefix h) i hi).symm.trans (letter_prefix h i hi))
    simp only [letter,Prod.Lex.toLex_le_toLex] at lft rgt
    have := key_step h
    have := key_step g
    omega
  subst t
  have ak (i) := (h.key i).trans (g.key i).symm
  have ao (i) := (h.off i).trans (g.off i).symm
  have ab (i) := (h.bit i).trans (g.bit i).symm
  have e := hu.1.eq_or_lt.resolve_right fun f => (translate f ak ao ab).not_ge hv.2
  subst u
  refine ⟨rfl,ext ?_ ?_ ?_⟩ <;> intro i
  · have := ak i
    omega
  · have := ao i
    omega
  · have := ab i
    omega

theorem tail_diff (h : Diff a x y (unitStep l s)) : x.tail s < y.tail s := by
  rw [← sub_pos,tail,tail,← sum_sub_distrib]
  simp [h.bit, unitStep]

theorem tail_rise (ha : Independent (4^(L+2)) a)
    (h : Diff a x y (unitStep l s)) (hu : u ∈ Set.Icc x y) (hv : v ∈ Set.Icc x y)
    (g : Diff a u v z) (b : ∀ i, bill price z i ≤ 2 * price l s)
    (inc : u.tail s < v.tail s) : x = u ∧ y = v := by
  have eq (i) (hi : i ≠ l) : ∀ j, z i j = 0 := by
    rcases lt_or_gt_of_ne hi with hh|hh
    · exact early_zero ha h hu hv g b i hh
    · exact late_zero b i hh
  have change_bit (j) : (v.bit j : ℤ) - u.bit j = z l j := by
    rw [g.bit]
    exact sum_eq_single_of_mem _ (mem_univ l) (fun i _ hi => eq i hi j)
  rw [← sub_pos,tail,tail,← sum_sub_distrib] at inc
  simp_rw [change_bit] at inc
  obtain ⟨t,ht,f⟩ := one_forward g (b l) inc
  have e : z = unitStep l t := by
    funext i j
    by_cases hi : i = l
    · subst i; simpa [unitStep] using f j
    · simp [unitStep,hi,eq i hi]
  rw [e] at g
  exact isolated h hu hv g ht

theorem cost_step (h : Diff a x y (unitStep l s)) :
    cost (cap L d) price a x y ≤ price l s := by
  refine cost_le (.inr ⟨_,h,fun i => ?_⟩)
  by_cases e : i = l
  · subst i
    simp [bill,unitStep,apply_ite Int.natAbs,ite_mul]
  · simp [bill,unitStep,e]

noncomputable abbrev rho (a : Fin (2*d) → ℕ) (x y : Word L d M) := dist (cap L d) price a x y

theorem rho_metric (a : Fin (2*d) → ℕ) :
    Metric (rho a : Word L d M → _ → _) :=
  dist_metric (Nat.mul_pos (Nat.pow_pos (by decide)) base_pos) price_pos

theorem rise_edge (ha : Independent (4^(L+2)) a)
    (h : Diff a x y (unitStep l s)) (hu : u ∈ Set.Icc x y) (hv : v ∈ Set.Icc x y)
    (e : rho a u v ≤ 2 * rho a x y) (inc : u.tail s < v.tail s) :
    x = u ∧ y = v := by
  have b : cost (cap L d) price a u v ≤ 2 * price l s := by
    refine le_trans ?_ (Nat.mul_le_mul_left 2 (cost_step h))
    unfold rho dist at e
    exact_mod_cast e
  obtain ⟨z,g,f⟩ := (cost_spec _ _ _ u v).resolve_left (not_le.mpr (b.trans_lt (short_cap l s)))
  exact tail_rise ha h hu hv g (fun i => (f i).trans b) inc

theorem move_forced (ha : Independent (4^(L+2)) a) (m : Move a x y) :
    Forced (rho a) 2 x y := by
  obtain ⟨l,s,h⟩ := m
  refine ⟨step_lt h,fun E hE => ?_⟩
  by_contra bad
  have same : ConstantOn (rho a) E x y (2 * rho a x y) (fun w => x.tail s = w.tail s) := by
    intro u v mem hu hv e
    have equal : u.tail s = v.tail s := by
      rcases lt_trichotomy (u.tail s) (v.tail s) with b|b|b
      · obtain ⟨rfl,rfl⟩ := rise_edge ha h hu hv e b
        exact (bad (.inl mem)).elim
      · exact b
      · rw [(rho_metric a).symm u v] at e
        obtain ⟨rfl,rfl⟩ := rise_edge ha h hv hu e b
        exact (bad (.inr mem)).elim
    simp only [equal]
  exact (tail_diff h).ne ((hE x y (step_lt h) _ same).mp rfl)

end IntervalLink.Word
