import SumRank.LevelsUnion
import SumRank.Line
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Prod

/-! # The square has large paired rank

At each level take (aᵢ,bᵢ) and (bᵢ,aᵢ) as the two ends of a pair.
Their distance is four times the level radius. Any arrow missing
its partner achieves at most three times that radius.
-/

namespace SumRank.Levels
noncomputable section
open Finset
open scoped Classical

variable {n m r : ℕ} {A : Fin n → Fin n → ℝ}

theorem finite_balls (A : Fin n → Fin n → ℝ) (x : Point n) (R : ℝ) :
    Set.Finite {y | dist A x y ≤ R} := by
  obtain ⟨N,hN⟩ := exists_nat_gt R
  refine (finite_toSet ((range (N+x.1+1)) ×ˢ (univ : Finset (Vertex n)))).subset ?_
  intro y hy
  refine mem_product.mpr ⟨mem_range.mpr ?_,mem_univ _⟩
  by_cases same : x.1 = y.1
  · omega
  change dist A x y ≤ R at hy
  rw [dist,ite_eq_right same] at hy
  have lo : (y.1:ℝ) < N := by
    have h := rad_pos x.1
    unfold rad at hy h
    linarith only [hy,hN,h]
  have : y.1 < N := Nat.cast_lt.mp lo
  omega

theorem unbounded (o : Orientation A) (hn : 0 < n) : Unbounded (dist A) := by
  intro M
  obtain ⟨k,hk⟩ := exists_nat_gt M
  let i : Fin n := ⟨0,hn⟩
  refine ⟨(k,false,i),(k,true,i),?_⟩
  simp [dist,base,o.diag,rad]
  linarith only [hk,Nat.cast_nonneg (α := ℝ) k]

def sample (k : ℕ) : Paired n → Point n × Point n
  | .inl i => ((k,false,i),(k,true,i))
  | .inr i => ((k,true,i),(k,false,i))

theorem paired (o : Orientation A) (k : ℕ) (i : Paired n) :
    sumDist (dist A) (dist A) (sample k i) (sample k (reversal n i)) = 4 * rad k := by
  cases i <;> simp [reversal,sample,sumDist,dist,base,o.diag] <;> linarith

theorem other (o : Orientation A) (k : ℕ) {i j : Paired n} (ne : j ≠ reversal n i) :
    sumDist (dist A) (dist A) (sample k i) (sample k j) ≤ 3 * rad k := by
  have short (u v : Fin n) : rad k * (if u = v then 0 else (1 : ℝ)) +
      rad k * (if u = v then 0 else (1 : ℝ)) ≤ 3 * rad k := by
    split <;> linarith only [rad_pos k]
  have cross (u v : Fin n) (diff : u ≠ v) :
      rad k * (2 + A u v) + rad k * (2 + A v u) ≤ 3 * rad k := by
    rw [← mul_add,show 2 + A u v + (2 + A v u) = 3 by linarith only [o.pair _ _ diff],
      mul_comm]
  rcases i with u|u <;> rcases j with v|v <;> simp only [sample,sumDist,dist,base]
  · exact short u v
  · exact cross u v (fun eq => ne (congrArg Sum.inr eq.symm))
  · exact cross v u (fun eq => ne (congrArg Sum.inl eq))
  exact short u v

theorem square (o : Orientation A) (size : m ≤ n) (B : ℝ) :
    ¬ JL (sumDist (dist A) (dist A)) m B := by
  obtain ⟨k,hk⟩ := exists_nat_gt B
  have scale : B < rad k := hk.trans (lt_add_one _)
  let f : Paired m → Paired n := Sum.map (Fin.castLE size) (Fin.castLE size)
  have inj : Function.Injective f :=
    (Fin.castLE_injective size).sumMap (Fin.castLE_injective size)
  have rev (i) : f (reversal m i) = reversal n (f i) := by cases i <;> rfl
  let z : Paired m → Point n × Point n := sample k ∘ f
  let D := sumDist (dist A) (dist A)
  intro h
  obtain ⟨p,ne,cost⟩ := h z
  let drop (i) := D (z i) (z (reversal m i)) - D (z i) (z (p i))
  have missed (i) (hi : p i ≠ reversal m i) : rad k ≤ drop i := by
    have diff : f (p i) ≠ reversal n (f i) := fun eq => hi (inj (eq.trans (rev i).symm))
    unfold drop D z
    simp only [Function.comp_apply,rev,paired o]
    linarith only [other o k diff]
  have nn (i) : 0 ≤ drop i := by
    by_cases same : p i = reversal m i
    · simp [drop,same]
    exact (rad_pos _).le.trans (missed _ same)
  obtain ⟨i,hi⟩ : ∃ i, p i ≠ reversal m i := by
    by_contra! agree
    exact ne (Equiv.ext agree)
  have lt : B < ∑ j, drop j := scale.trans_le ((missed i hi).trans
    (single_le_sum (fun j _ => nn j) (mem_univ i)))
  unfold drop D at lt
  rw [sum_sub_distrib] at lt
  linarith only [cost,lt]

/-- The rank bound in the line test and the simultaneous failure at
every smaller positive order in the self-product. -/
theorem example_of_orientation (o : Orientation A) (hn : 0 < n)
    (rank : ¬ Minor A (r+1) 0) :
    Metric (dist A) ∧ Unbounded (dist A) ∧
    (∀ x R, Set.Finite {y | dist A x y ≤ R}) ∧
    Lists (dist A) (2*r+4+1) 0 ∧ JL (sumDist (dist A) lineDist) (2*r+4+1) 0 ∧
    ∀ m ≤ n, ∀ B, ¬ JL (sumDist (dist A) (dist A)) m B := by
  have lists := (lists_iff _ _ _).mpr (dist_rank o rank)
  exact ⟨metric o,unbounded o hn,finite_balls A,lists,lists.line,fun _ h => square o h⟩

end
end SumRank.Levels
