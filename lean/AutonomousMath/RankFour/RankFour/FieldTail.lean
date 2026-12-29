import RankFour.CommonSigns
import RankFour.DyadicBound

/-! A single finite field realizes the tail of the union over models.
We use the odd exterior power argument (compare Antieau and Williams,
arXiv:1403.3770v2, Lemma 5 and Theorem 6) before choosing the field.
Only after specializing a witness of least 2-adic order do we use direct sums. -/

namespace RankFour.Signed

open Visible

variable {α β : Type} [Finite α] {W : β → FreeGroup α} {neg : β → Bool} {d : ℕ}

/-- The least 2-adic order over all fields is attained over a finite field.
There is no assumption that the union over fields is closed under addition. -/
theorem SomeField.least_order (h : SomeField W neg d) (hd : 0 < d) :
    ∃ (k : Type) (_ : Field k) (_ : Finite k) (a m : ℕ),
      (2 : k) ≠ 0 ∧ Odd m ∧ Solvable W neg k (2^a*m) ∧
      ∀ n, SomeField W neg n → 2^a ∣ n := by
  obtain ⟨a, hg, m, hm, K, field, two, u, rel⟩ :=
    dyadic_gcd (S := {n | SomeField W neg n}) ⟨d,h,hd.ne'⟩ (by
      rintro n ⟨F, inst, hF, sol⟩ j hj
      exact ⟨F,inst,hF,Solvable.choose sol hj⟩)
  have pos : 0 < 2^a*m := Nat.mul_pos (by positivity) hm.pos
  obtain ⟨k, inst, fin, v, hk, _, hv⟩ := specialize_signs two pos W neg u rel
  refine ⟨k,inst,fin,a,m,hk,hm,⟨v,?_⟩,Nat.dvd_setGcd_iff.mp (dvd_of_eq hg.symm)⟩
  intro b
  rw [hv]
  split <;> rfl

variable {I T : Type} [Finite I] [Finite T] {s : CycleGraph.Data I T}

/-- The same finite field realizes a size r of least 2-adic order and
every multiple of the eventual divisor beyond the explicit bound for r. -/
theorem Simultaneous.finite_field_bound (h : Simultaneous s W neg)
    (hd : 0 < d) (att : AnyModel s d) :
    ∃ (k : Type) (_ : Field k) (_ : Finite k) (a m : ℕ),
      (2 : k) ≠ 0 ∧ Odd m ∧
      (∀ n, 0 < n → AnyModel s n → 2^a ∣ n) ∧
      let r := 2^a*m
      BlockFit k s.adj r (4*r) ∧
      ∀ n, 0 < n → (m-1)*r.choose (r/2) < n+r → 2^a ∣ n → BlockFit k s.adj n (4*n) := by
  obtain ⟨k, inst, fin, a, m, hk, hm, sol, dvd⟩ :=
    ((h.some_iff hd).mp att).least_order hd
  have fit (n : ℕ) (hn : 0 < n) (hs : Solvable W neg k n) : BlockFit k s.adj n (4*n) :=
    ((h.1 k hk).2 n _ hn).mpr (Or.inr ⟨rfl,hs⟩)
  refine ⟨k,inst,fin,a,m,hk,hm,fun n hn ha => dvd n ((h.some_iff hn).mp ha),
    fit _ (Nat.mul_pos (by positivity) hm.pos) sol, ?_⟩
  intro n hn hb hv
  exact fit n hn ((uniform_dyadic_bound rfl hm hb hv W neg).1 k sol)

/-- Beyond a single threshold, allowing the model to depend on the size
gives exactly the same sizes as working over one fixed finite field. -/
theorem Simultaneous.finite_field_tail (h : Simultaneous s W neg)
    (hd : 0 < d) (att : AnyModel s d) :
    ∃ (k : Type) (_ : Field k) (_ : Finite k) (a N : ℕ), (2 : k) ≠ 0 ∧
      ∀ n ≥ N, (AnyModel s n ↔ BlockFit k s.adj n (4*n)) ∧
        (BlockFit k s.adj n (4*n) ↔ 2^a ∣ n) := by
  obtain ⟨k, inst, fin, a, m, hk, _, dvd, _, fit⟩ := h.finite_field_bound hd att
  let r := 2^a*m
  refine ⟨k,inst,fin,a,(m-1)*r.choose (r/2) + 1,hk,?_⟩
  intro n hn
  have pos : 0 < n := by omega
  have back : BlockFit k s.adj n (4*n) → AnyModel s n := fun f => Or.inl ⟨k,inst,f⟩
  have forward := fit n pos (Nat.lt_add_right _ (Nat.lt_of_succ_le hn))
  exact ⟨⟨forward ∘ dvd n pos,back⟩,⟨dvd n pos ∘ back,forward⟩⟩

end RankFour.Signed
