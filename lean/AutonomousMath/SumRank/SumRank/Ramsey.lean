import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Fin.Tuple
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! # Ordered finite Ramsey theorem

For arity k+1, first thin the sequence until the color of each
increasing tuple depends only on its first index. The thinning
uses the theorem at arity k. A final pigeonhole argument makes
the color constant.
-/

namespace SumRank
open Finset
open scoped Classical

private theorem ordered_fiber (m : ℕ) (C : Type*) [Finite C] :
    ∃ n : ℕ, ∀ g : Fin n → C, ∃ a : Fin m → Fin n, StrictMono a ∧ ∃ c, ∀ i, g (a i) = c := by
  let := Fintype.ofFinite C
  refine ⟨Fintype.card C * m + 1,fun g => ?_⟩
  obtain ⟨c,h⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card g (n := m)
    (by rw [Fintype.card_fin]; exact Nat.lt_succ_self _)
  let S := univ.filter fun i => g i = c
  let b : Fin m ↪o Fin S.card := Fin.castLEOrderEmb h.le
  exact ⟨S.orderEmbOfFin rfl ∘ b,(S.orderEmbOfFin rfl).strictMono.comp b.strictMono,
    c,fun i => (mem_filter.mp (S.orderEmbOfFin_mem rfl (b i))).2⟩

/-- An increasing tuple avoiding index zero may be indexed in the tail. -/
private theorem tail_tuple {k s : ℕ} {v : Fin k → Fin (s+1)} (inc : StrictMono v)
    (avoid : ∀ i, v i ≠ 0) :
    ∃ u : Fin k → Fin s, StrictMono u ∧ ∀ i, (u i).succ = v i := by
  let u (i) := (v i).pred (avoid i)
  have eq (i) : (u i).succ = v i := Fin.succ_pred _ _
  refine ⟨u,?_,eq⟩
  intro i j lt
  rw [← Fin.succ_lt_succ_iff,eq,eq]
  exact inc lt

private def UniformTuples (C : Type*) (k : ℕ) : Prop :=
  ∀ m : ℕ, ∃ n : ℕ, ∀ f : (Fin k → Fin n) → C,
    ∃ a : Fin m → Fin n, StrictMono a ∧
      ∃ c, ∀ v : Fin k → Fin m, StrictMono v → f (a ∘ v) = c

/-- At each new first index, choose a tail homogeneous for the coloring
obtained by fixing that index, and then thin the tail recursively. -/
private theorem by_first {C : Type*} {k : ℕ} (lower : UniformTuples C k) (s : ℕ) :
    ∃ n : ℕ, ∀ f : (Fin (k+1) → Fin n) → C,
      ∃ a : Fin s → Fin n, StrictMono a ∧
        ∃ g : Fin s → C, ∀ v : Fin (k+1) → Fin s, StrictMono v → f (a ∘ v) = g (v 0) := by
  induction s with
  | zero =>
    exact ⟨0,fun _ => ⟨id,strictMono_id,Fin.elim0,fun v _ => Fin.elim0 (v 0)⟩⟩
  | succ s ih =>
    obtain ⟨n,h⟩ := ih
    obtain ⟨N,thin⟩ := lower n
    refine ⟨N+1,fun f => ?_⟩
    let link (u : Fin k → Fin N) := f (Fin.cons 0 (Fin.succ ∘ u))
    obtain ⟨b,hb,c,hc⟩ := thin link
    let d := Fin.succ ∘ b
    obtain ⟨a,ha,g,hg⟩ := h (fun v => f (d ∘ v))
    let A : Fin (s+1) → Fin (N+1) := Fin.cons 0 (d ∘ a)
    let G : Fin (s+1) → C := Fin.cons c g
    have mono : StrictMono A := Fin.strictMono_cons.mpr
      ⟨fun _ => Fin.succ_pos _,(Fin.strictMono_succ.comp hb).comp ha⟩
    refine ⟨A,mono,G,fun v inc => ?_⟩
    by_cases first : v 0 = 0
    · have nz (i : Fin k) : (v ∘ Fin.succ) i ≠ 0 :=
        (first.symm.trans_lt (inc (Fin.succ_pos i))).ne'
      obtain ⟨u,hu,eq⟩ := tail_tuple (inc.comp Fin.strictMono_succ) nz
      have same : A ∘ v = Fin.cons 0 (Fin.succ ∘ (b ∘ (a ∘ u))) := by
        funext i
        cases i using Fin.cases with
        | zero => simp [A,first]
        | succ j =>
          have e : (u j).succ = v j.succ := eq j
          simp [A,← e,d]
      rw [same,first,show G 0 = c from Fin.cons_zero _ _]
      exact hc (a ∘ u) (ha.comp hu)
    have nz (i) : v i ≠ 0 :=
      ((Fin.zero_le _).lt_of_ne (Ne.symm first) |>.trans_le (inc.monotone (Fin.zero_le i))).ne'
    obtain ⟨u,hu,eq⟩ := tail_tuple inc nz
    have same : A ∘ v = d ∘ (a ∘ u) := by
      funext i
      simp [A,← eq i]
    rw [same,← eq 0,show G (u 0).succ = g (u 0) from Fin.cons_succ _ _ _]
    exact hg u hu

private theorem homogeneous (C : Type*) [Finite C] (k : ℕ) : UniformTuples C k := by
  induction k with
  | zero =>
    intro m
    refine ⟨m,fun f => ⟨id,strictMono_id,f Fin.elim0,fun v _ => ?_⟩⟩
    exact congrArg f (funext fun i => Fin.elim0 i)
  | succ k ih =>
    intro m
    obtain ⟨s,hs⟩ := ordered_fiber m C
    obtain ⟨n,hn⟩ := by_first ih s
    refine ⟨n,fun f => ?_⟩
    obtain ⟨a,ha,g,hg⟩ := hn f
    obtain ⟨b,hb,c,hc⟩ := hs g
    exact ⟨a ∘ b,ha.comp hb,c,fun v hv => (hg (b ∘ v) (hb.comp hv)).trans (hc (v 0))⟩

/-- Finite Ramsey for increasing tuples of arbitrary arity. The coloring
is allowed on all tuples and only its values on increasing tuples matter. -/
theorem ramsey (k m : ℕ) (C : Type*) [Finite C] :
    ∃ n : ℕ, ∀ f : (Fin k → Fin n) → C,
      ∃ a : Fin m → Fin n, StrictMono a ∧
        ∃ c, ∀ v : Fin k → Fin m, StrictMono v → f (a ∘ v) = c :=
  homogeneous C k m

theorem ramsey2 (m : ℕ) (C : Type) [Finite C] :
    ∃ n : ℕ, ∀ f : Fin n → Fin n → C,
      ∃ a : Fin m → Fin n, StrictMono a ∧
        ∀ i j i' j' : Fin m, i < j → i' < j' → f (a i) (a j) = f (a i') (a j') := by
  obtain ⟨n,h⟩ := ramsey 2 m C
  refine ⟨n,fun f => ?_⟩
  obtain ⟨a,ha,c,hc⟩ := h (fun v => f (v 0) (v 1))
  have same (i j : Fin m) (ij : i < j) : f (a i) (a j) = c := by
    apply hc ![i,j]
    apply Fin.strictMono_iff_lt_succ.mpr
    intro t
    fin_cases t
    exact ij
  exact ⟨a,ha,fun i j i' j' ij ij' => (same i j ij).trans (same i' j' ij').symm⟩

theorem ramsey3 (m : ℕ) (C : Type) [Finite C] :
    ∃ n : ℕ, ∀ f : Fin n → Fin n → Fin n → C,
      ∃ a : Fin m → Fin n, StrictMono a ∧
        ∀ i j k i' j' k' : Fin m, i < j → j < k → i' < j' → j' < k' →
          f (a i) (a j) (a k) = f (a i') (a j') (a k') := by
  obtain ⟨n,h⟩ := ramsey 3 m C
  refine ⟨n,fun f => ?_⟩
  obtain ⟨a,ha,c,hc⟩ := h (fun v => f (v 0) (v 1) (v 2))
  have same (i j k : Fin m) (ij : i < j) (jk : j < k) : f (a i) (a j) (a k) = c := by
    apply hc ![i,j,k]
    apply Fin.strictMono_iff_lt_succ.mpr
    intro t
    fin_cases t
    · exact ij
    exact jk
  exact ⟨a,ha,fun i j k i' j' k' ij jk ij' jk' =>
    (same i j k ij jk).trans (same i' j' k' ij' jk').symm⟩

theorem ramsey4 (m : ℕ) (C : Type) [Finite C] :
    ∃ n : ℕ, ∀ f : Fin n → Fin n → Fin n → Fin n → C,
      ∃ a : Fin m → Fin n, StrictMono a ∧
        ∀ i j k l i' j' k' l' : Fin m,
          i < j → j < k → k < l → i' < j' → j' < k' → k' < l' →
            f (a i) (a j) (a k) (a l) = f (a i') (a j') (a k') (a l') := by
  obtain ⟨n,h⟩ := ramsey 4 m C
  refine ⟨n,fun f => ?_⟩
  obtain ⟨a,ha,c,hc⟩ := h (fun v => f (v 0) (v 1) (v 2) (v 3))
  have same (i j k l : Fin m) (ij : i < j) (jk : j < k) (kl : k < l) :
      f (a i) (a j) (a k) (a l) = c := by
    apply hc ![i,j,k,l]
    apply Fin.strictMono_iff_lt_succ.mpr
    intro t
    fin_cases t
    · exact ij
    · exact jk
    exact kl
  exact ⟨a,ha,fun i j k l i' j' k' l' ij jk kl ij' jk' kl' =>
    (same i j k l ij jk kl).trans (same i' j' k' l' ij' jk' kl').symm⟩

end SumRank
