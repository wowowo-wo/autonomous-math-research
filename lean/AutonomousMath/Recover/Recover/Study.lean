import Recover.RowCost

/-! # A row algorithm with an arbitrary continuation -/
namespace Recover
open Finset Real
open scoped Classical

variable {X : Type} [Fintype X] {U : Domain X} {P : Goal X} {D : ℕ}

theorem study (p : Predictor U P D) (x : X) (B a : Bill X) (S : Domain X)
    (sub : S ⊆ U) (hd : 0 < D) (ha : ∀ d ∈ S, 0 ≤ a d) (hb : ∀ d ∈ S, 0 ≤ B d)
    (fin : ContinueRow p x B a S) {t : ℕ} (V : Guesses X t)
    (m : ℕ) (ht : t ≤ D*(1+m)) : Plan P S (rcost p x B a S V m) := by
  have nn : 0 < (Fintype.card X:ℝ) :=
    by exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty X from ⟨x⟩)
  by_cases ne : S.Nonempty
  case neg => exact .empty ne
  by_cases done : P S
  · refine .done done ?_
    intro d h
    unfold rcost
    have := premium_pos nn (ha d h) D (total d x V) m
    have := p.nonneg sub d h
    have := hb d h
    positivity
  rcases ht.eq_or_lt with h|h
  · exact commit_row p V fin ha nn hd h
  have go {u v : X} {d : Table X} : ContinueRow p x B a (ask S u v d) :=
    fun T k => fin T (k.trans ask_sub)
  rcases p.step sub ne done with ⟨u,v,k,f⟩|⟨w,hw,conf⟩
  · refine .query u v (fun d h' => ?_)
    have dec := unknown_lt (ask_sub (d := d)) k known_ask
    refine Plan.mono (study p x B a (ask S u v d) (ask_sub.trans sub) hd
      (fun e he => ha e he.1) (fun e he => hb e he.1) go V m ht) ?_
    intro e he
    have l := f e he.1
    rw [repr_ask he] at l
    unfold rcost
    linarith
  let cost (y : X) (d : Table X) : ℝ :=
    B d + 100*p.funds S d + (D*(1+m)-t : ℕ) +
      premium (Fintype.card X) D (a d) (total d x V + err d x (w x))
        (m + loss d x (w x) y)
  refine .uniform univ ⟨x,mem_univ _⟩ cost ?_ ?_
  · intro y _
    refine .query x y (fun d hd' => ?_)
    let z : ℕ := if w x y = d x y then 0 else 1
    have hsub : ask S x y d ⊆ S := ask_sub
    have rank : z = 0 ∨ unknown (ask S x y d) < unknown S := by
      by_cases e : w x y = d x y
      · exact Or.inl (ite_eq_left e)
      · exact Or.inr (unknown_lt hsub (fun h => e (hw d hd' x y h)) known_ask)
    have weak := unknown_le hsub
    have hmore : t+1 ≤ D*(1+(m+z)) := by
      rw [← Nat.add_assoc, Nat.mul_add]
      omega
    refine Plan.mono (study p x B a (ask S x y d) (hsub.trans sub) hd
      (fun e he => ha e he.1) (fun e he => hb e he.1) go
      (insertRow (w x) V) (m+z) hmore) ?_
    intro e he
    have hf := p.mono sub hsub e he
    have eq : loss e x (w x) y = z := by simp [loss,z,he.2,apply_ite]
    unfold rcost cost
    rw [total_more, Nat.cast_add, eq, Nat.cast_sub hmore, Nat.cast_sub ht]
    push_cast
    dsimp [z]
    split
    · push_cast
      linarith
    · rename_i bad
      have hh := conf hsub e he x y known_ask (by rwa [he.2])
      push_cast
      linarith
  · intro d hd'
    unfold cost rcost
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
    conv_rhs => rw [mul_add]
    exact add_le_add le_rfl (premium_avg nn (ha d hd') d x (w x) (total d x V) m D)
termination_by (unknown S, D*(1+m)-t)
decreasing_by
  · exact Prod.Lex.left _ _ dec
  rcases rank with rfl'|l
  · by_cases k : unknown (ask S x y d) = unknown S
    · dsimp [z] at rfl'
      rw [rfl', Nat.add_zero, k]
      exact Prod.Lex.right _ (by omega)
    · exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.left _ _ l

end Recover
