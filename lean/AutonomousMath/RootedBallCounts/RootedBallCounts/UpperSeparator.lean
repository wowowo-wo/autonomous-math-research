import RootedBallCounts.UpperSeparatorCount
import RootedBallCounts.UpperSeparatorScale

/-!
An explicit separator hypothesis gives simultaneous linear bounds on
logarithmic type count and the number of directed edges. The hypothesis
is expressed on one representative of each graph type at each order.
-/
namespace RootedBallCounts.Glue
open Finset Real
noncomputable section
open scoped Classical

def edges {V : Type*} [Fintype V] (E : V → V → Prop) :=
  (univ : Finset (V × V)).filter fun p => E p.1 p.2

theorem Join.edge_bound {A B V : Type*} [Fintype V] [Fintype A] [Fintype B]
    {G : V → V → Prop} {L : A → A → Prop} {R : B → B → Prop} (j : Join G L R) :
    (edges G).card ≤ (edges L).card + (edges R).card := by
  let l := fun e : A × A => (j.map (.inl e.1), j.map (.inl e.2))
  let r := fun e : B × B => (j.map (.inr e.1), j.map (.inr e.2))
  have sub : edges G ⊆ (edges L).image l ∪ (edges R).image r := by
    rintro ⟨x,y⟩ he
    obtain ⟨a,b,ha,hb,h⟩ := (j.union x y).mp (mem_filter.mp he).2
    subst x y
    cases a with
    | inl u =>
      cases b with
      | inl v => exact mem_union.mpr (Or.inl (mem_image.mpr
          ⟨(u,v),mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩))
      | inr v => contradiction
    | inr u =>
      cases b with
      | inr v => exact mem_union.mpr (Or.inr (mem_image.mpr
          ⟨(u,v),mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩))
      | inl v => contradiction
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le))

variable {T : ℕ → Type*} [∀ n, Fintype (T n)]
variable (E : ∀ n, T n → Fin n → Fin n → Prop)

def Distinct :=
  ∀ n (i j : T n), (∃ f : Fin n ≃ Fin n, ∀ x y, E n i x y ↔ E n j (f x) (f y)) → i = j

/-- A bound k on overlap and feasible child sizes apply to every type at
the given order. The children themselves must belong to the family. -/
def Splits (H : ℝ) (N : ℕ) :=
  ∀ n, N ≤ n → ∃ k : ℕ, (k : ℝ) ≤ H * √(n:ℝ) ∧ ∀ i, split E n k i

theorem crude (distinct : Distinct E) (n : ℕ) : entropy T n ≤ (n:ℝ)^2 := by
  let code (i : T n) (p : Fin n × Fin n) : Bool := decide (E n i p.1 p.2)
  have inj : Function.Injective code := by
    intro i j eq
    refine distinct n i j ⟨Equiv.refl _,fun x y => ?_⟩
    have h := congrFun eq (x,y)
    simpa [code] using h
  have size : Fintype.card (T n) ≤ 2^(n*n) := by
    simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_prod,Fintype.card_fin]
      using Fintype.card_le_of_injective code inj
  have z := log_le_log (show 0 < max 1 (Fintype.card (T n) : ℝ) from
    lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    (max_le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := n*n)) (by exact_mod_cast size))
  rw [log_pow, Nat.cast_mul] at z
  unfold entropy
  rw [pow_two]
  exact z.trans (mul_le_of_le_one_right (by positivity) (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]))

def factor (H : ℝ) (N : ℕ) := 11*N + 400*(1+H)

theorem linear (distinct : Distinct E) {H : ℝ} {N : ℕ}
    (hh : 0 ≤ H) (large : (40*H)^4 ≤ N) (splitAll : Splits E H N)
    (n : ℕ) (hn : 2 ≤ n) :
    entropy T n ≤ factor H N * n ∧ ∀ i, ((edges (E n i)).card : ℝ) ≤ factor H N * n := by
  let C := factor H N
  have c : 400*(1+H) ≤ C := by unfold C factor; linarith [Nat.cast_nonneg (α := ℝ) N]
  have cp : 0 ≤ C := by linarith
  have all (m : ℕ) (hm : 2 ≤ m) :
      entropy T m ≤ C * pot m ∧ ∀ i, ((edges (E m i)).card : ℝ) ≤ C * pot m := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      have m2 : (2:ℝ) ≤ m := by exact_mod_cast hm
      by_cases big : N ≤ m
      · obtain ⟨k,hk,parts⟩ := splitAll m big
        have step (p : Sizes m k) :
            (2+2*(k:ℝ))*log ((m:ℝ)+1) +
            C*pot p.val.1.val + C*pot p.val.2.val ≤ C*pot m := by
          obtain ⟨_,_,h₁,h₂,h₃,h₄⟩ := p.property
          exact step_budget m2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
            (by exact_mod_cast h₁) (by exact_mod_cast h₂)
            (by exact_mod_cast h₃) (by exact_mod_cast h₄)
            (Nat.cast_nonneg _) hk hh (large.trans (Nat.cast_le.mpr big)) c
        constructor
        · by_cases pos : 0 < Fintype.card (T m)
          · obtain ⟨p,hp⟩ := recurrence T m k pos (cardinal E (distinct m) parts)
            obtain ⟨h₁,h₂,h₃,h₄,_,_⟩ := p.property
            exact hp.trans ((add_le_add (add_le_add le_rfl
              (ih _ (by omega) h₁).1) (ih _ (by omega) h₂).1).trans (step p))
          · have z : Fintype.card (T m) = 0 := by omega
            have nonneg : 0 ≤ pot m := by linarith [base m2]
            simpa [entropy,z] using mul_nonneg cp nonneg
        · intro i
          obtain ⟨p,l,r,j,_⟩ := parts i
          obtain ⟨h₁,h₂,h₃,h₄,_,_⟩ := p.property
          have hl := (ih _ (by omega) h₁).2 l
          have hr := (ih _ (by omega) h₂).2 r
          have he := (Nat.cast_le (α := ℝ)).mpr j.edge_bound
          rw [Nat.cast_add] at he
          have extra : 0 ≤ (2+2*(k:ℝ))*log ((m:ℝ)+1) :=
            mul_nonneg (by positivity) (log_nonneg (by linarith))
          linarith only [he,hl,hr,extra,step p]
      · have le : (m:ℝ) ≤ N := Nat.cast_le.mpr (le_of_not_ge big)
        have cap : 11*(m:ℝ) ≤ C := by unfold C factor; linarith
        have bp := base m2
        have budget : (m:ℝ)^2 ≤ C * pot m := by
          linarith only [mul_le_mul_of_nonneg_right cap (by linarith : 0 ≤ pot m),
            mul_le_mul_of_nonneg_left bp (Nat.cast_nonneg (α := ℝ) m)]
        refine ⟨(crude E distinct m).trans budget,fun i => le_trans ?_ budget⟩
        have size : (edges (E m i)).card ≤ m*m := by
          simpa only [Fintype.card_prod,Fintype.card_fin] using card_le_univ (edges (E m i))
        rw [pow_two]
        exact_mod_cast size
  have less : C * pot n ≤ C * n := mul_le_mul_of_nonneg_left
    (sub_le_self _ (pow_nonneg (root_nonneg _) _)) cp
  exact ⟨(all n hn).1.trans less,fun i => ((all n hn).2 i).trans less⟩

end
end RootedBallCounts.Glue
