import FlowPacking

/-!
# Triangle systems and greedy packing for trimmed tests

Coordinates may encode unordered pairs in any order. The cut identity
is needed only on distinct terminals. For each system of triangle
witnesses, only the coordinates it actually uses contribute to the
number of orthant cones.
-/
namespace FlowPacking

open Finset Module

variable {I D A : Type*} [Fintype D] [Fintype A] [DecidableEq A]
  [Fintype I] [LinearOrder I] {η : ℝ} {Q : Set (D → ℝ)} {y q : I → D → ℝ}

omit [Fintype I] in
/-- Restrict a sequence to any ordered subset and the corresponding tests. -/
theorem Greedy.restrict (g : Greedy η Q y q) (p : I → Prop) :
    Greedy η Q (fun i : Subtype p => y i.val) (fun i => q i.val) :=
  ⟨fun i => g.nonneg i.val, fun i => g.mem i.val, fun i => g.maximizes i.val,
    fun i => g.violates i.val, fun i j h => g.earlier i.val j.val h⟩

omit [Fintype I] in
/-- Reindex the coordinates and restrict the comparison set to the tests
appearing in the sequence. -/
theorem Greedy.reindex (g : Greedy η Q y q) {E : Type*} [Fintype E]
    (e : E ≃ D) :
    Greedy η (Set.range (fun i => q i ∘ e)) (fun i => y i ∘ e) (fun i => q i ∘ e) := by
  have hh (i j : I) : pair (y i ∘ e) (q j ∘ e) = pair (y i) (q j) :=
    e.sum_comp (fun d => y i d * q j d)
  refine ⟨fun i d => g.nonneg i (e d), fun i => ⟨i,rfl⟩, ?_, ?_, ?_⟩
  · rintro i _ ⟨j,rfl⟩
    exact (hh i j).trans_le ((g.maximizes i _ (g.mem j)).trans_eq (hh i i).symm)
  · exact fun i => (g.violates i).trans_eq (hh i i).symm
  · exact fun i j h => (hh j i).trans_le (g.earlier i j h)

/-- The slack map for a specified triple of active coordinates at each
terminal. -/
def slackMap (u v w : A → D) : (D → ℝ) →ₗ[ℝ] (A → ℝ) where
  toFun x a := x (u a) + x (v a) - x (w a)
  map_add' x y := by
    ext a
    simp only [Pi.add_apply]
    ring
  map_smul' t x := by
    ext a
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    ring

/-- Evaluation on the singleton cuts gives twice the identity. Hence the
slack map has full row rank, even when some of the coordinates coincide
between different rows. -/
theorem slack_rank (u v w : A → D) (z : A → D → ℝ)
    (hz : ∀ i a, slackMap u v w (z i) a = if i = a then 2 else 0) :
    Fintype.card A + finrank ℝ (LinearMap.ker (slackMap u v w)) = Fintype.card D := by
  let L := slackMap u v w
  have hsurj : Function.Surjective L := by
    intro y
    refine ⟨∑ i, (y i / 2) • z i, ?_⟩
    rw [map_sum]
    funext a
    rw [Finset.sum_apply]
    rw [Finset.sum_eq_single a]
    · rw [map_smul, Pi.smul_apply, smul_eq_mul]
      change y a / 2 * slackMap u v w (z a) a = y a
      rw [hz, ite_eq_left rfl]
      ring
    · intro i _ hi
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
      change y i / 2 * slackMap u v w (z i) a = 0
      rw [hz, ite_eq_right hi, mul_zero]
    · intro h
      exact False.elim (h (mem_univ a))
  have hrank := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_pi, finrank_pi] at hrank
  exact hrank


/-- A fixed system of tight triangles imposes one independent equation
per terminal. Its active coordinate set has at most three times as many
members as the terminal set. -/
theorem Greedy.system_bound [Nonempty A]
    (g : Greedy η Q y q) (hη : 0 < η) (hu : η ≤ 1)
    (hp : ∀ i d, 0 ≤ q i d)
    (p₁ p₂ p₃ : A → D) (cut : A → D → ℝ)
    (hcut : ∀ i a, cut i (p₁ a) + cut i (p₂ a) - cut i (p₃ a) = if i = a then 2 else 0)
    (htight : ∀ i a, q i (p₁ a) + q i (p₂ a) - q i (p₃ a) = 0) :
    (Fintype.card I : ℝ) ≤ (3 * (Fintype.card A : ℝ)) ^ (3 * Fintype.card A) *
      (20 / Real.sqrt η) ^ (Fintype.card D - Fintype.card A - 1) := by
  classical
  let f : A ⊕ A ⊕ A → D := Sum.elim p₁ (Sum.elim p₂ p₃)
  let P : D → Prop := fun d => d ∈ Set.range f
  let S := {d // P d}
  let U := {d // ¬ P d}
  let E : S ⊕ U ≃ D := Equiv.sumCompl P
  let u : A → S := fun a => ⟨p₁ a, .inl a, rfl⟩
  let v : A → S := fun a => ⟨p₂ a, .inr (.inl a), rfl⟩
  let w : A → S := fun a => ⟨p₃ a, .inr (.inr a), rfl⟩
  let : Nonempty S := ⟨u (Classical.arbitrary A)⟩
  have hc : Fintype.card S ≤ 3 * Fintype.card A := by
    have h : Fintype.card S ≤ Fintype.card (A ⊕ A ⊕ A) :=
      Fintype.card_le_of_surjective (fun x => (⟨f x,x,rfl⟩ : S)) (by
        rintro ⟨_,x,rfl⟩
        exact ⟨x,rfl⟩)
    rw [Fintype.card_sum, Fintype.card_sum] at h
    omega
  have ht := Fintype.card_congr E
  rw [Fintype.card_sum] at ht
  let W := LinearMap.ker (slackMap u v w)
  have hr : Fintype.card A + finrank ℝ W = Fintype.card S :=
    slack_rank u v w (fun i d => cut i d.val) (fun i a => hcut i a)
  have he : finrank ℝ W + Fintype.card U - 1 =
      Fintype.card D - Fintype.card A - 1 := by omega
  have hpow : (Fintype.card S : ℝ) ^ finrank ℝ W ≤
      (3 * (Fintype.card A : ℝ)) ^ (3 * Fintype.card A) := by
    have hk : 0 < Fintype.card A := Fintype.card_pos
    exact_mod_cast (Nat.pow_le_pow_left hc (finrank ℝ W)).trans
      (Nat.pow_le_pow_right (by omega) (by omega : finrank ℝ W ≤ 3 * Fintype.card A))
  have h := (g.reindex E).subspace_bound hη hu (fun i d => hp i (E d)) W (le_refl _)
    (fun i => LinearMap.mem_ker.mpr (by funext a; exact htight i a))
  rw [he] at h
  exact h.trans (mul_le_mul_of_nonneg_right hpow (by positivity))


omit [Fintype D] [Fintype A] in
/-- The triangle slack of a singleton cut vanishes unless the cut
isolates the middle terminal. -/
theorem cut_slack (e : A → A → D) (cut : A → D → ℝ)
    (hcut : ∀ z a b, a ≠ b → cut z (e a b) = if z = a ∨ z = b then 1 else 0)
    (i a b c : A) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    cut i (e a b) + cut i (e a c) - cut i (e b c) = if i = a then 2 else 0 := by
  rw [hcut i a b hab, hcut i a c hac, hcut i b c hbc]
  by_cases ia : i = a
  · subst i
    simp [hab, hac]
    norm_num
  by_cases ib : i = b
  · subst i
    simp [ia, hbc]
  simp [ia, ib]

/-- A choice of two other, distinct terminals for each middle terminal. -/
def ValidSystem (t : A → A × A) : Prop :=
  ∀ a, a ≠ (t a).1 ∧ a ≠ (t a).2 ∧ (t a).1 ≠ (t a).2

/-- Partition a greedy sequence by one witnessing system per trimmed
test. With k terminals and d coordinates there are at most k^(2k)
systems, each with effective dimension d - k. -/
theorem Greedy.trimmed_bound [Nonempty A]
    (g : Greedy η Q y q) (hη : 0 < η) (hu : η ≤ 1)
    (hp : ∀ i d, 0 ≤ q i d)
    (e : A → A → D) (cut : A → D → ℝ)
    (hcut : ∀ z a b, a ≠ b → cut z (e a b) = if z = a ∨ z = b then 1 else 0)
    (ht : ∀ i a, ∃ b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      q i (e a b) + q i (e a c) - q i (e b c) = 0) :
    (Fintype.card I : ℝ) ≤ (Fintype.card A : ℝ) ^ (2 * Fintype.card A) *
      (3 * (Fintype.card A : ℝ)) ^ (3 * Fintype.card A) *
      (20 / Real.sqrt η) ^ (Fintype.card D - Fintype.card A - 1) := by
  classical
  choose b c h using ht
  let J := {t : A → A × A // ValidSystem t}
  let f (i : I) : J := ⟨fun a => (b i a,c i a),
    fun a => ⟨(h i a).1, (h i a).2.1, (h i a).2.2.1⟩⟩
  have hj : (Fintype.card J : ℝ) ≤ (Fintype.card A : ℝ) ^ (2 * Fintype.card A) := by
    have hh := Fintype.card_subtype_le (ValidSystem (A := A))
    rw [Fintype.card_fun, Fintype.card_prod, ← pow_two, ← pow_mul] at hh
    exact_mod_cast hh
  have hf (j : J) : (Fintype.card {i // f i = j} : ℝ) ≤
      (3 * (Fintype.card A : ℝ)) ^ (3 * Fintype.card A) *
      (20 / Real.sqrt η) ^ (Fintype.card D - Fintype.card A - 1) := by
    refine (g.restrict (fun i => f i = j)).system_bound hη hu (fun i => hp i.val)
      (fun a => e a (j.val a).1) (fun a => e a (j.val a).2)
      (fun a => e (j.val a).1 (j.val a).2) cut ?_ ?_
    · intro i a
      exact cut_slack e cut hcut i a _ _ (j.property a).1 (j.property a).2.1 (j.property a).2.2
    · rintro ⟨i,rfl⟩ a
      exact (h i a).2.2.2
  have hsum := sum_le_sum (s := univ) (fun j _ => hf j)
  have hcard := Fintype.sum_fiberwise f (fun _ => (1 : ℝ))
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at hcard hsum
  rw [hcard] at hsum
  rw [mul_assoc]
  exact hsum.trans (mul_le_mul_of_nonneg_right hj (by positivity))

/-- Universal constants for the number of tests. The numerical value
merely absorbs the number of systems and the sphere-packing constant. -/
theorem absorb_constants (k m : ℕ) (hk : 2 ≤ k) (hm : m ≤ k ^ 2)
    (hη : 0 < η) (hu : η ≤ 1) :
    (k : ℝ) + (k : ℝ) ^ (2 * k) * (3 * (k : ℝ)) ^ (3 * k) *
      (20 / Real.sqrt η) ^ m ≤ (34560 : ℝ) ^ (k ^ 2) * (1 / Real.sqrt η) ^ m := by
  have hk₁ : 1 ≤ k := by omega
  have hk₂ : k ≤ k ^ 2 := Nat.le_self_pow (by decide) _
  have hk₃ : k ≤ 2 ^ k := (Nat.lt_two_pow_self).le
  have hnat : k + k ^ (2 * k) * (3 * k) ^ (3 * k) * 20 ^ m ≤ 34560 ^ (k ^ 2) := by
    have h0 : k ≤ 17280 ^ (k ^ 2) :=
      hk₃.trans ((Nat.pow_le_pow_left (by decide : 2 ≤ 17280) _).trans
        (Nat.pow_le_pow_right (by decide) hk₂))
    have h1 : k ^ (2 * k) ≤ 4 ^ (k ^ 2) := by
      calc
        _ ≤ (2 ^ k) ^ (2 * k) := Nat.pow_le_pow_left hk₃ _
        _ = (2 ^ 2) ^ (k ^ 2) := by rw [← pow_mul, ← pow_mul]; ring
        _ = _ := by norm_num
    have h2 : (3 * k) ^ (3 * k) ≤ 216 ^ (k ^ 2) := by
      have h3 : 3 ≤ (3 : ℕ) ^ k := by
        simpa using Nat.pow_le_pow_right (by decide : 3 > 0) hk₁
      have h4 : 3 * k ≤ 6 ^ k :=
        (Nat.mul_le_mul h3 hk₃).trans_eq (mul_pow 3 2 k).symm
      calc
        _ ≤ (6 ^ k) ^ (3 * k) := Nat.pow_le_pow_left h4 _
        _ = (6 ^ 3) ^ (k ^ 2) := by rw [← pow_mul, ← pow_mul]; ring
        _ = _ := by norm_num
    have hb : k ^ (2 * k) * (3 * k) ^ (3 * k) * 20 ^ m ≤ 17280 ^ (k ^ 2) := by
      have h := Nat.mul_le_mul (Nat.mul_le_mul h1 h2)
        (Nat.pow_le_pow_right (by decide : 20 > 0) hm)
      rw [← mul_pow, ← mul_pow] at h
      exact h
    have h2' : 2 ≤ (2 : ℕ) ^ (k ^ 2) := by
      simpa using Nat.pow_le_pow_right (by decide : 2 > 0) (hk₁.trans hk₂)
    calc
      _ ≤ 17280 ^ (k ^ 2) + 17280 ^ (k ^ 2) := Nat.add_le_add h0 hb
      _ = 2 * 17280 ^ (k ^ 2) := (two_mul _).symm
      _ ≤ 2 ^ (k ^ 2) * 17280 ^ (k ^ 2) := Nat.mul_le_mul_right _ h2'
      _ = _ := by rw [← mul_pow]; norm_num
  have hreal : (k : ℝ) + (k : ℝ) ^ (2 * k) * (3 * (k : ℝ)) ^ (3 * k) * 20 ^ m ≤
      (34560 : ℝ) ^ (k ^ 2) := by exact_mod_cast hnat
  have hs : 1 ≤ (1 / Real.sqrt η) ^ m := by
    apply one_le_pow₀
    apply (one_le_div (Real.sqrt_pos.mpr hη)).mpr
    exact Real.sqrt_le_one.mpr hu
  have ht := mul_le_mul_of_nonneg_right hreal (le_trans zero_le_one hs)
  rw [add_mul, mul_assoc (_ * _), ← mul_pow, ← mul_div_assoc, mul_one] at ht
  exact (add_le_add_left (le_mul_of_one_le_right (Nat.cast_nonneg k) hs) _).trans ht

#print axioms slack_rank
#print axioms cut_slack
#print axioms Greedy.system_bound
#print axioms Greedy.trimmed_bound

#print axioms absorb_constants

end FlowPacking
