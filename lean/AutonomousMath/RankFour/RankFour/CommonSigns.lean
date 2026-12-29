import RankFour.VisibleProfile
import RankFour.RegularSigns
import RankFour.SignedDyadic

/-! Finite-group characterization of existence, including simultaneous
attainment. Neither a single field nor a single solution needs to realize
all the sizes feasible over varying fields. -/

namespace RankFour.Signed

open Module Visible

variable {α β : Type} (W : β → FreeGroup α) (neg : β → Bool)

def FiniteSigns : Prop :=
  ∃ (Q : Type) (_ : Group Q) (_ : Fintype Q) (j : Q) (v : α → Q),
    j ≠ 1 ∧ j * j = 1 ∧ (∀ x, j * x = x * j) ∧
    ∀ b, FreeGroup.lift v (W b) = if neg b then j else 1

def SomeField (d : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K), (2 : K) ≠ 0 ∧ Solvable W neg K d

def Common (d : ℕ) : Prop :=
  (∀ (K : Type) [Field K], (2 : K) ≠ 0 → Solvable W neg K d) ∧
    ∀ (K : Type) [RCLike K], UnitarySolvable W neg K d

variable {W neg} {d : ℕ}

theorem SomeField.finite [Finite α] (h : SomeField W neg d) (hd : 0 < d) :
    FiniteSigns W neg := by
  obtain ⟨K,field,two,u,eq⟩ := h
  exact finite_signs two hd W neg u eq

theorem FiniteSigns.common (h : FiniteSigns W neg) : ∃ d, 0 < d ∧ Common W neg d := by
  obtain ⟨Q,grp,fin,j,v,ne,sq,cen,rel⟩ := h
  obtain ⟨n,pos,⟨p⟩⟩ := make_pairs ne sq cen
  have ok (K : Type) [Field K] (b : β) :
      (FreeGroup.lift (p.rep K ∘ v) (W b)).val = if neg b then -1 else 1 := by
    have e : FreeGroup.lift (p.rep K ∘ v) = (p.rep K).comp (FreeGroup.lift v) := by
      ext
      simp
    rw [e, MonoidHom.comp_apply, rel]
    split
    · rw [p.sign]
      rfl
    · rw [map_one]
      rfl
  exact ⟨n,pos,fun K _ _ => ⟨_,ok K⟩,
    fun K _ => ⟨_,fun a => p.rep_mem K (v a),ok K⟩⟩

variable {I T : Type} [Finite I] [Finite T] {s : CycleGraph.Data I T}

theorem Simultaneous.some_iff (h : Simultaneous s W neg) (hd : 0 < d) :
    AnyModel s d ↔ SomeField W neg d := by
  constructor
  · rintro (⟨K,field,fit⟩|⟨K,rc,fit⟩)
    · by_cases two : (2 : K) = 0
      · have := h.2.2 K two _ _ fit
        omega
      exact ⟨K, field, two, (((h.1 K two).2 d _ hd).mp fit |>.resolve_left (lt_irrefl _)).2⟩
    · obtain ⟨v,_,eq⟩ := ((h.2.1 K d _ hd).mp fit |>.resolve_left (lt_irrefl _)).2
      exact ⟨K,inferInstance,by norm_num,v,eq⟩
  · rintro ⟨K,field,two,sol⟩
    exact Or.inl ⟨K,field,((h.1 K two).2 d _ hd).mpr (Or.inr ⟨rfl,sol⟩)⟩

theorem Simultaneous.common_iff (h : Simultaneous s W neg) (hd : 0 < d) :
    AllModels s d ↔ Common W neg d := by
  unfold AllModels Common
  simp only [h.2.1 _ d _ hd, lt_self_iff_false, false_or, true_and]
  apply and_congr_left'
  exact forall_congr' fun K => forall_congr' fun _ => forall_congr' fun two => by
    simp [(h.1 K two).2 d _ hd]

theorem Simultaneous.existence [Finite α] (h : Simultaneous s W neg) :
    ((∃ d, 0 < d ∧ AnyModel s d) ↔ FiniteSigns W neg) ∧
    (FiniteSigns W neg ↔ ∃ d, 0 < d ∧ AllModels s d) := by
  have first : (∃ d, 0 < d ∧ AnyModel s d) → FiniteSigns W neg := by
    rintro ⟨d, hd, a⟩
    exact ((h.some_iff hd).mp a).finite hd
  have next : FiniteSigns W neg → ∃ d, 0 < d ∧ AllModels s d := by
    intro a
    obtain ⟨d,hd,c⟩ := a.common
    exact ⟨d,hd,(h.common_iff hd).mpr c⟩
  have last : (∃ d, 0 < d ∧ AllModels s d) → ∃ d, 0 < d ∧ AnyModel s d := by
    rintro ⟨d,hd,c⟩
    exact ⟨d,hd,Or.inl ⟨ℚ,inferInstance,c.1 ℚ (by norm_num)⟩⟩
  exact ⟨⟨first,last ∘ next⟩,⟨next,first ∘ last⟩⟩

/-- An arbitrary intersection of model conditions has this property:
for a common starting size the same threshold works in every model. -/
theorem common_dyadic (hc : Common W neg d) (hd : 0 < d) :
    ∃ a : ℕ, (∀ n, Common W neg n → 2^a ∣ n) ∧
      (∃ m, Odd m ∧ Common W neg (2^a*m)) ∧
      ∃ N : ℕ, ∀ n ≥ N, Common W neg n ↔ 2^a ∣ n := by
  let S : AddSubmonoid ℕ :=
    { carrier := {n | Common W neg n}
      zero_mem' := ⟨fun _ _ _ => Solvable.zero, fun _ _ => UnitarySolvable.zero⟩
      add_mem' := fun x y => ⟨fun K _ h => Solvable.add (x.1 K h) (y.1 K h),
        fun K _ => UnitarySolvable.add (x.2 K) (y.2 K)⟩ }
  exact dyadic_tail S ⟨d,hc,hd.ne'⟩ (fun _ x _ hk =>
    ⟨fun K _ h => (x.1 K h).choose hk,fun K _ => (x.2 K).choose hk⟩)

end RankFour.Signed
