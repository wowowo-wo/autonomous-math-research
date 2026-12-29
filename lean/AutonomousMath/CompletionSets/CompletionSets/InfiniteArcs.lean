import CompletionSets.InfiniteTree
import CompletionSets.Transfer
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # Splitting a decreasing sequence of allowances -/

namespace CompletionSets.Obstruction
noncomputable section
open scoped Classical

variable {X : Type*}

variable {w : Table X} {c : X → ℝ}

theorem small_allowance (nn : ∀ x, 0 ≤ c x) (pos : ∀ x y, x ≠ y → 0 < w x y)
    (eq : ∀ x y, x ≠ y → w x y = c x + c y) (fail : ¬ UniformAway w) :
    ∀ ε : ℝ, 0 < ε → ∃ x, 0 < c x ∧ c x < ε := by
  unfold UniformAway at fail
  push Not at fail
  intro ε h
  obtain ⟨x,y,ne,t⟩ := fail ε h
  have lt := pos x y ne
  rw [eq x y ne] at t lt
  by_cases hx : 0 < c x
  · exact ⟨x,hx,by linarith only [t,nn y]⟩
  exact ⟨y,by linarith only [lt,hx],by linarith only [t,nn x]⟩

theorem decreasing (small : ∀ ε : ℝ, 0 < ε → ∃ x, 0 < c x ∧ c x < ε) :
    ∃ f : ℕ → X, Function.Injective f ∧ (∀ n, 0 < c (f n)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ n, c (f (2*n+2)) + c (f (2*n+3)) < ε := by
  choose next pos less using small
  let step (n : ℕ) (u : {x // 0 < c x}) :=
    min (c u.val) (1/((n:ℝ)+1))
  have good (n) (u) : 0 < step n u :=
    lt_min u.property (div_pos zero_lt_one (by positivity))
  let seq : ℕ → {x // 0 < c x} := Nat.rec
    ⟨next 1 zero_lt_one,pos 1 zero_lt_one⟩
    (fun n u => ⟨next _ (good n u),pos _ (good n u)⟩)
  let f (n) := (seq n).val
  have short (n) : c (f (n+1)) < step n (seq n) := less _ (good _ _)
  have dec : StrictAnti (fun n => c (f n)) :=
    strictAnti_nat_of_succ_lt fun n => (short n).trans_le (min_le_left _ _)
  have inj : Function.Injective f := fun _ _ h => dec.injective (congrArg c h)
  refine ⟨f,inj,fun n => (seq n).property,fun ε hε => ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (half_pos hε)
  have low : c (f (n+1)) < ε/2 := ((short n).trans_le (min_le_right _ _)).trans hn
  have a : c (f (2*n+2)) < c (f (n+1)) := dec (show n+1 < 2*n+2 by omega)
  have b : c (f (2*n+3)) < c (f (n+1)) := dec (show n+1 < 2*n+3 by omega)
  exact ⟨n,(add_lt_add (a.trans low) (b.trans low)).trans_eq (add_halves _)⟩

/-- Use the first two terms as the centers. Subsequent even and odd
terms form two disjoint sequences of leaves, one at each center. -/
theorem arcs (nn : ∀ x, 0 ≤ c x) (pos : ∀ x y, x ≠ y → 0 < w x y)
    (eq : ∀ x y, x ≠ y → w x y = c x + c y) (fail : ¬ UniformAway w) :
    ∃ U : Table X, Strict U ∧ ∃ x y, x ≠ y ∧
      ∀ ε : ℝ, 0 < ε → ∃ a b, a ≠ b ∧ U x a + U b y = w a b ∧ w a b < ε := by
  obtain ⟨f,inj,hp,tiny⟩ := decreasing (small_allowance nn pos eq fail)
  let P (z : X) := ∃ n : ℕ, z = f (2*n)
  have left : P (f 0) := ⟨0,rfl⟩
  have right : ¬ P (f 1) := by
    rintro ⟨n,h⟩
    have := inj h
    omega
  obtain ⟨U,m,u,v⟩ := tree_metric (c := c) left right
  refine ⟨U,m,f 0,f 1,inj.ne (by decide),fun ε hε => ?_⟩
  obtain ⟨n,h⟩ := tiny ε hε
  have l : P (f (2*n+2)) := ⟨n+1,rfl⟩
  have r : ¬ P (f (2*n+3)) := by
    rintro ⟨k,t⟩
    have := inj t
    omega
  have ne : f (2*n+2) ≠ f (2*n+3) := inj.ne (by omega)
  refine ⟨_,_,ne,?_,(eq _ _ ne).trans_lt h⟩
  rw [u _ (inj.ne (by omega)) (inj.ne (by omega)) l (hp _),
    v _ (inj.ne (by omega)) (inj.ne (by omega)) r (hp _),eq _ _ ne]

end
end CompletionSets.Obstruction
