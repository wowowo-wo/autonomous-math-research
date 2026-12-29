import Recover.Predictor
import Mathlib.Tactic.Linarith

/-! # Prediction from a mass on version spaces

Two different answers need not partition the mass. An upper bound on the
overcounting suffices for both the uncertain and the confident cases.
-/

namespace Recover

variable {X : Type} {U S T : Domain X} {A D : ℕ}

structure Mass (U : Domain X) (A : ℕ) where
  w : Domain X → ℝ
  pos : ∀ {S}, S ⊆ U → S.Nonempty → 0 < w S
  le_one : ∀ {S}, S ⊆ U → w S ≤ 1
  mono : ∀ {S T}, S ⊆ U → T ⊆ S → w T ≤ w S
  split : ∀ {S}, S ⊆ U → ∀ x y d, d ∈ S → ∀ e, e ∈ S → d x y ≠ e x y →
    w (ask S x y d) + w (ask S x y e) ≤ (1 + 1/(4*(A:ℝ))) * w S

namespace Mass

open Real

/-- An uncertain question loses a fixed fraction of the current mass.
An incorrect confident prediction loses a factor of at least `A`. -/
private theorem dichotomy (W : Mass U A) (ha : 2 ≤ A) (su : S ⊆ U) (ne : S.Nonempty) :
    (∃ x y, ¬ Known S x y ∧ ∀ d ∈ S,
      W.w (ask S x y d) ≤ (1-1/(4*(A:ℝ))) * W.w S) ∨
    ∃ f : Table X, Agree S f ∧ ∀ {T}, T ⊆ S → ∀ d ∈ T, ∀ x y,
      Known T x y → f x y ≠ d x y → W.w T * A ≤ W.w S := by
  have ap : 0 < (A:ℝ) := by exact_mod_cast (show 0 < A by omega)
  have sp := W.pos su ne
  by_cases weak : ∃ x y, ∀ d ∈ S,
      W.w (ask S x y d) ≤ (1-1/(4*(A:ℝ))) * W.w S
  · obtain ⟨x, y, bad⟩ := weak
    refine Or.inl ⟨x, y, ?_, bad⟩
    intro fixed
    obtain ⟨d, hd⟩ := ne
    have eq : ask S x y d = S := Set.Subset.antisymm ask_sub
      (fun e he => ⟨he, fixed e he d hd⟩)
    have bound := bad d hd
    rw [eq, sub_mul, one_mul] at bound
    have loss : 0 < 1/(4*(A:ℝ)) * W.w S := by positivity
    linarith
  push Not at weak
  choose guess hg large using weak
  refine Or.inr ⟨fun x y => guess x y x y, ?_, ?_⟩
  · intro d hd x y fixed
    exact fixed _ (hg x y) d hd
  · intro T sub d hd x y fixed wrong
    have small := W.split su x y _ (hg x y) d (sub hd) wrong
    have lower := large x y
    have upper := W.mono (ask_sub.trans su) (show T ⊆ ask S x y d from
      fun e he => ⟨sub he, fixed e he d hd⟩)
    have bound : W.w T ≤ 1/(4*(A:ℝ)) * (2*W.w S) := by linarith
    rw [div_mul_eq_mul_div, one_mul] at bound
    have := (le_div_iff₀ (show 0 < 4*(A:ℝ) by positivity)).mp bound
    linarith

private theorem weak_drop {a d s t : ℝ} (ha : 2 ≤ a) (hd : 16*a*a ≤ d)
    (sp : 0 < s) (tp : 0 < t) (loss : t ≤ (1-1/(4*a))*s) :
    1 * log a ≤ d * (log s - log t) := by
  have ap : 0 < a := by linarith
  have dp : 0 ≤ d := le_trans (by positivity) hd
  have frac := (div_le_iff₀ sp).mpr loss
  have l := log_le_sub_one_of_pos (div_pos tp sp)
  rw [log_div tp.ne' sp.ne'] at l
  have decline : 1/(4*a) ≤ log s - log t := by linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left decline dp)
  rw [← mul_div_assoc, mul_one, one_mul]
  apply le_trans (log_le_sub_one_of_pos ap)
  apply (le_div_iff₀ (by positivity : 0 < 4*a)).mpr
  nlinarith

private theorem strong_drop {a d s t : ℝ} (ap : 0 < a) (dp : 0 ≤ d)
    (tp : 0 < t) (loss : t*a ≤ s) :
    d * log a ≤ d * (log s - log t) := by
  have l := log_le_log (mul_pos tp ap) loss
  rw [log_mul tp.ne' ap.ne'] at l
  exact mul_le_mul_of_nonneg_left (by linarith) dp

/-- A terminal answer can cross the cutoff in one step. The extra unit
inside the parentheses pays for that last update. -/
private noncomputable def credit (a d base floor s : ℝ) :=
  if base < s then d * (1 + log (s / floor) / log a) else 0

private theorem reserve {a d floor s : ℝ} (ap : 1 < a) (dp : 0 ≤ d)
    (fp : 0 < floor) (cap : floor ≤ s) :
    d ≤ d * (1 + log (s / floor) / log a) := by
  have ln := log_nonneg ((one_le_div fp).mpr cap)
  have pos := div_nonneg ln (log_pos ap).le
  nlinarith

private theorem spend {a d base floor s t price : ℝ} (ap : 1 < a) (dp : 0 ≤ d)
    (fp : 0 < floor) (cap : floor ≤ s) (tp : 0 < t)
    (active : base < s) (cost : price ≤ d)
    (drop : price * log a ≤ d * (log s - log t)) :
    credit a d base floor t + price ≤ credit a d base floor s := by
  unfold credit
  rw [ite_eq_left active]
  split
  · have part : price ≤ d * ((log s - log t) / log a) := by
      rw [← mul_div_assoc]
      exact (le_div_iff₀ (log_pos ap)).mpr drop
    rw [log_div tp.ne' fp.ne', log_div (fp.trans_le cap).ne' fp.ne']
    simp only [sub_div] at part ⊢
    linarith
  · rw [zero_add]
    exact cost.trans (reserve ap dp fp cap)

/-- The lower comparison mass can depend on the input. It enters only the
budget analysis. The choice of each question depends on the version space. -/
private theorem build (W : Mass U A) (ha : 2 ≤ A) (hD : 16*A*A ≤ D)
    (P : Goal X) (base : ℝ) (floor : Bill X)
    (stop : ∀ S ⊆ U, S.Nonempty → W.w S ≤ base → P S)
    (pos : ∀ d ∈ U, 0 < floor d)
    (cap : ∀ S ⊆ U, base < W.w S → ∀ d ∈ S, floor d ≤ W.w S)
    (small : ∀ d ∈ U, floor d ≤ 1) :
    ∃ p : Predictor U P D, ∀ d ∈ U,
      p.funds U d ≤ D * (1 + log (1 / floor d) / log A) := by
  have a2 : 2 ≤ (A:ℝ) := by exact_mod_cast ha
  have ap : 1 < (A:ℝ) := by linarith
  have d16 : 16*(A:ℝ)*A ≤ D := by exact_mod_cast hD
  have dp : 0 ≤ (D:ℝ) := by positivity
  have d1 : 1 ≤ (D:ℝ) := by nlinarith
  let F : Domain X → Bill X := fun S d => credit A D base (floor d) (W.w S)
  have nn {S : Domain X} (su : S ⊆ U) (d : Table X) (hd : d ∈ S) : 0 ≤ F S d := by
    dsimp only [F, credit]
    split
    · rename_i active
      exact dp.trans (reserve ap dp (pos _ (su hd)) (cap _ su active _ hd))
    · exact le_rfl
  have charge {S T : Domain X} (su : S ⊆ U) (sub : T ⊆ S) (d : Table X)
      (hd : d ∈ T) (active : base < W.w S) {price : ℝ} (cost : price ≤ D)
      (drop : price * log A ≤ D * (log (W.w S) - log (W.w T))) :
      F T d + price ≤ F S d :=
    spend ap dp (pos _ (su (sub hd))) (cap _ su active _ (sub hd))
      (W.pos (sub.trans su) ⟨d, hd⟩) active cost drop
  refine ⟨⟨F, nn, ?_, ?_⟩, ?_⟩
  · intro S T su sub d hd
    have w := W.mono su sub
    by_cases active : base < W.w S
    · have lp := log_le_log (W.pos (sub.trans su) ⟨d, hd⟩) w
      have step := charge su sub d hd active dp (by
        rw [zero_mul]
        exact mul_nonneg dp (sub_nonneg.mpr lp))
      simpa using step
    · have inactive : ¬base < W.w T := fun lt => active (lt.trans_le w)
      simp [F, credit, active, inactive]
  · intro S su ne go
    have active : base < W.w S := lt_of_not_ge (fun h => go (stop S su ne h))
    rcases W.dichotomy ha su ne with ⟨x, y, fresh, loss⟩ | ⟨f, agree, loss⟩
    · refine Or.inl ⟨x, y, fresh, ?_⟩
      intro d hd
      have tp := W.pos (ask_sub.trans su) (show (ask S x y d).Nonempty from ⟨d, mem_ask hd⟩)
      exact charge su ask_sub d (mem_ask hd) active d1
        (weak_drop a2 d16 (W.pos su ne) tp (loss d hd))
    · refine Or.inr ⟨f, agree, ?_⟩
      intro T sub d hd x y fixed wrong
      exact charge su sub d hd active le_rfl (strong_drop (by linarith) dp
        (W.pos (sub.trans su) ⟨d, hd⟩) (loss sub d hd x y fixed wrong))
  · intro d hd
    dsimp only [F, credit]
    have fp := pos d hd
    split
    · have uw := W.le_one (Set.Subset.refl U)
      have us := W.pos (Set.Subset.refl U) ⟨d, hd⟩
      have lg := log_le_log (div_pos us fp) (div_le_div_of_nonneg_right uw fp.le)
      exact mul_le_mul_of_nonneg_left
        (add_le_add_right (div_le_div_of_nonneg_right lg (log_pos ap).le) _) dp
    · exact dp.trans (reserve ap dp fp (small d hd))

theorem clipped (W : Mass U A) (ha : 2 ≤ A) (hD : 16*A*A ≤ D)
    {base : ℝ} (hb : 0 < base) (hu : base ≤ 1) :
    ∃ p : Predictor U (fun S => S.Subsingleton ∨ W.w S ≤ base) D,
      ∀ d ∈ U, p.funds U d ≤ D * (1 + log (1 / base) / log A) :=
  W.build ha hD _ base (fun _ => base) (fun _ _ _ h => Or.inr h)
    (fun _ _ => hb) (fun _ _ he _ _ => he.le) (fun _ _ => hu)

theorem unbounded (W : Mass U A) (ha : 2 ≤ A) (hD : 16*A*A ≤ D) :
    ∃ p : Predictor U (fun S => S.Subsingleton) D,
      ∀ d ∈ U, p.funds U d ≤ D * (1 + log (1 / W.w {d}) / log A) :=
  W.build ha hD _ 0 (fun d => W.w {d})
    (fun _ su ne h => ((W.pos su ne).not_ge h).elim)
    (fun d hd => W.pos (Set.singleton_subset_iff.mpr hd) (Set.singleton_nonempty d))
    (fun _ su _ _ hd => W.mono su (Set.singleton_subset_iff.mpr hd))
    (fun _ hd => W.le_one (Set.singleton_subset_iff.mpr hd))

end Mass
end Recover
