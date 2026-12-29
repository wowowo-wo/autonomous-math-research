import PlaneFit.Select

/-!
# The planar fitting guarantee

We include the exact branch and clearing denominators. For every finite
rational table there are outputs of the stated procedure, and every
such output compares with all real placements simultaneously.
-/

namespace PlaneFit

variable {V : Type*} {D : V → V → ℝ} {a b o z : V} {X Y : V → ℝ}

/-- Starting tolerance when the largest (integral) reading is positive. -/
noncomputable def start (M : ℝ) : ℝ := 1 / (10^10 * M^7)

/-- A bit length bound for the number of doublings. -/
theorem doubling_bound {M : ℝ} (hp : 0 < M) {L : ℕ} (hL : M ≤ (2:ℝ)^L) :
    M ≤ start M * 2^(34 + 8*L) := by
  unfold start
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity : (0:ℝ) < 10^10 * M^7)]
  calc
    M * (10^10 * M^7) = 10^10 * M^8 := by ring
    _ ≤ 2^34 * ((2:ℝ)^L)^8 :=
      mul_le_mul (by norm_num) (pow_le_pow_left₀ hp.le hL 8) (by positivity) (by positivity)
    _ = _ := by rw [pow_add, Nat.mul_comm 8 L, pow_mul]

/-- The two branches after choosing a longest pair and the maximum
entry of a row of the cleared residual table. -/
def Output (D : V → V → ℝ) (a b o z : V) (X Y : V → ℝ) : Prop :=
  (LineTest (cleared D a b) o z ∧ X = proj D a b ∧ Fits D 0 X Y) ∨
    (¬ LineTest (cleared D a b) o z ∧ ∃ n, Selected D a b (start (D a b)) n X Y)

theorem output_guarantee (hD : Table D) (hint : ∀ i j, ∃ m : ℤ, D i j = (m : ℝ))
    (hM : 0 < D a b) (hmax : ∀ i j, D i j ≤ D a b)
    (hrow : ∀ i, cleared D a b o i ≤ cleared D a b o z) :
    (∃ X Y, Output D a b o z X Y) ∧
    (∀ X Y, Output D a b o z X Y → Competitive D X Y) := by
  have hp : 0 < start (D a b) := by unfold start; positivity
  constructor
  · by_cases e : LineTest (cleared D a b) o z
    · obtain ⟨Y, hY⟩ := line_test_exact hD hM hrow e
      exact ⟨_, Y, Or.inl ⟨e, rfl, hY⟩⟩
    obtain ⟨k,hk⟩ := dyadic_limit (M:=D a b) hp
    obtain ⟨n, _, X, Y, hs⟩ := selection_exists hD hmax hp hk
    exact ⟨X,Y, Or.inr ⟨e,n,hs⟩⟩
  · rintro X Y (⟨_,_,he⟩ | ⟨e, n, hs⟩)
    · exact exact_competitive he
    exact hs.competitive hD hmax hp
      (fun _ _ _ hf => failed_test_lower hD hint hM hmax hrow e hf)

/-- Maximum zero needs no projection. In the positive case either row
endpoint can be chosen from all maximizers. -/
def IntegerOutput (D : V → V → ℝ) (X Y : V → ℝ) : Prop :=
  ((∀ i j, D i j = 0) ∧ X = (fun _ => 0) ∧ Y = (fun _ => 0)) ∨
    ∃ a b o z, 0 < D a b ∧ (∀ i j, D i j ≤ D a b) ∧
      (∀ i, cleared D a b o i ≤ cleared D a b o z) ∧ Output D a b o z X Y

theorem integer_fitting [Fintype V] [Nonempty V]
    (hD : Table D) (hint : ∀ i j, ∃ m : ℤ, D i j = (m : ℝ)) :
    (∃ X Y, IntegerOutput D X Y) ∧
    (∀ X Y, IntegerOutput D X Y → Competitive D X Y) := by
  constructor
  · obtain ⟨⟨a,b⟩,_,hab⟩ := Finset.exists_max_image Finset.univ
      (fun p : V × V => D p.1 p.2) Finset.univ_nonempty
    have hmax (i j : V) : D i j ≤ D a b := hab (i,j) (Finset.mem_univ _)
    rcases le_or_gt (D a b) 0 with h | h
    · exact ⟨_,_,Or.inl ⟨fun i j => le_antisymm ((hmax i j).trans h) (hD.nn i j),rfl,rfl⟩⟩
    obtain ⟨z, _, hz⟩ := Finset.exists_max_image Finset.univ (cleared D a b a)
      Finset.univ_nonempty
    have hrow (i : V) := hz i (Finset.mem_univ _)
    obtain ⟨X,Y,e⟩ := (output_guarantee hD hint h hmax hrow).1
    exact ⟨X,Y, Or.inr ⟨a,b,a,z,h,hmax,hrow,e⟩⟩
  · rintro X Y (⟨h,rfl,rfl⟩ | ⟨a,b,o,z,h,hmax,hrow,e⟩)
    · exact exact_competitive (zero_fit hD (fun i j => (h i j).le))
    exact (output_guarantee hD hint h hmax hrow).2 X Y e

end PlaneFit
