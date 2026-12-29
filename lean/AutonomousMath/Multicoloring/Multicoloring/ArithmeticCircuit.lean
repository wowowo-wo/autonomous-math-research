import Mathlib.NumberTheory.FrobeniusNumber
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.ModEq

/-! Binary addition circuits for additive monoids. Compare Ganz,
hexagon:2612.03015v1, Theorem 5.1, for doubling and addition in a directed
rank construction. Here one rounded solution supplies every slack-one width. -/

namespace Multicoloring.Arithmetic

variable {ι κ : Type} {T : κ → Fin 3 → ι} {o : ι} {d : ℕ}

def Feasible (T : κ → Fin 3 → ι) (o : ι) (d s : ℕ) : Prop :=
  ∃ x : ι → ℕ, (∀ i, x i ≤ d) ∧ x o = d ∧ ∀ k,
    x (T k 0) + x (T k 1) ≤ x (T k 2) ∧ x (T k 2) ≤ x (T k 0) + x (T k 1) + s

/-- Round the same rescaling down at every wire. Each gate loses at most one,
regardless of depth and fan-out. -/
theorem Feasible.round (h : Feasible T o d 0) (hd : 0 < d) (n : ℕ) :
    Feasible T o n 1 := by
  obtain ⟨x,hx,ho,he⟩ := h
  refine ⟨fun i => n * x i / d, fun i => ?_, by simp only [ho,Nat.mul_div_cancel _ hd], ?_⟩
  · exact (Nat.div_le_div_right (Nat.mul_le_mul_left n (hx i))).trans_eq
      (Nat.mul_div_cancel _ hd)
  intro k
  have eq : x (T k 2) = x (T k 0) + x (T k 1) := by have := he k; omega
  simp only [eq, Nat.mul_add]
  exact ⟨Nat.div_add_div_le_add_div, Nat.add_div_le_div_add_div_add_one ..⟩

private def Exact (T : κ → Fin 3 → ι) (x : ι → ℕ) : Prop :=
  ∀ k, x (T k 2) = x (T k 0) + x (T k 1)

private theorem exact_iff : Feasible T o d 0 ↔
    ∃ x, (∀ i, x i ≤ d) ∧ x o = d ∧ Exact T x := by
  simp only [Feasible, Exact, Nat.add_zero, ← le_antisymm_iff, eq_comm]

/-- A circuit for multiplication by n with input a, output o and wire
coefficients w. Exact assignments necessarily give the prescribed output. -/
private def Multiple (n : ℕ) : Prop :=
  ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ) (T : κ → Fin 3 → ι)
    (a o : ι) (w : ι → ℕ), w a = 1 ∧ w o = n ∧ (∀ i, w i ≤ n) ∧ Exact T w ∧
    ∀ x, Exact T x → x o = x a * n

private theorem extend {n : ℕ} (h : Multiple n) : Multiple (n+n) ∧ Multiple (n+1) := by
  obtain ⟨I,J,fi,fj,t,a,z,w,ha,hz,hw,eq,sound⟩ := h
  have step (j : I) (hj : ∀ x, Exact t x → x j = x a * w j) : Multiple (n+w j) := by
    let u : Option J → Fin 3 → Option I
      | none => ![some z, some j, none]
      | some k => some ∘ t k
    let v : Option I → ℕ
      | none => n+w j
      | some i => w i
    refine ⟨Option I, Option J, inferInstance, inferInstance, u, some a, none, v,
      ha, rfl, ?_, ?_, ?_⟩
    · rintro (_|i)
      · exact le_rfl
      · exact (hw i).trans (Nat.le_add_right _ _)
    · rintro (_|k)
      · change n+w j = w z + w j
        rw [hz]
      · exact eq k
    · intro x hx
      have sub : Exact t (x ∘ some) := fun k => hx (some k)
      change x none = x (some a) * (n+w j)
      refine (hx none).trans ?_
      rw [Nat.mul_add]
      exact congrArg₂ (· + ·) (sound _ sub) (hj _ sub)
  constructor
  · simpa only [hz] using step z (by rw [hz]; exact sound)
  · simpa only [ha] using step a (by simp [ha])

private theorem multiple (n : ℕ) (hn : 0 < n) : Multiple n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases e : n = 1
    · subst n
      exact ⟨Unit,Empty,inferInstance,inferInstance,Empty.elim,(),(),fun _ => 1,
        rfl,rfl,fun _ => le_rfl,fun i => i.elim,fun x _ => (Nat.mul_one _).symm⟩
    have dbl := (extend (ih (n/2) (by omega) (by omega))).1
    rcases show n = n/2+n/2 ∨ n = n/2+n/2+1 by omega with he|he
    · exact he.symm ▸ dbl
    · exact he.symm ▸ (extend dbl).2

private def Realizes (M : AddSubmonoid ℕ) : Prop :=
  ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ) (T : κ → Fin 3 → ι) (o : ι),
    (∀ x, Exact T x → x o ∈ M) ∧ ∀ d ∈ M, Feasible T o d 0

private theorem single (n : ℕ) (hn : 0 < n) : Realizes (AddSubmonoid.closure {n}) := by
  obtain ⟨I,J,fi,fj,t,a,z,w,_,hz,hw,eq,sound⟩ := multiple n hn
  refine ⟨I,J,fi,fj,t,z,?_,?_⟩
  · intro x hx
    exact AddSubmonoid.mem_closure_singleton.mpr
      ⟨x a, by simp [← sound x hx]⟩
  intro d hd
  obtain ⟨q,hq⟩ := AddSubmonoid.mem_closure_singleton.mp hd
  rw [nsmul_eq_mul, Nat.cast_id] at hq
  subst d
  apply exact_iff.mpr
  refine ⟨fun i => q * w i, fun i => Nat.mul_le_mul_left q (hw i), congrArg _ hz, ?_⟩
  intro k
  simp only [eq k, Nat.mul_add]

private theorem join {M N : AddSubmonoid ℕ} (a : Realizes M) (b : Realizes N) :
    Realizes (M ⊔ N) := by
  obtain ⟨I,J,fi,fj,t,z,sound,complete⟩ := a
  obtain ⟨I',J',fi',fj',t',z',sound',complete'⟩ := b
  let l : I → Option (I ⊕ I') := some ∘ Sum.inl
  let r : I' → Option (I ⊕ I') := some ∘ Sum.inr
  let u : Option (J ⊕ J') → Fin 3 → Option (I ⊕ I')
    | none => ![l z,r z',none]
    | some (.inl k) => l ∘ t k
    | some (.inr k) => r ∘ t' k
  refine ⟨Option (I ⊕ I'),Option (J ⊕ J'),inferInstance,inferInstance,u,none,?_,?_⟩
  · intro x hx
    exact AddSubmonoid.mem_sup.mpr ⟨_,sound (x ∘ l) (fun k => hx (some (.inl k))),
      _,sound' (x ∘ r) (fun k => hx (some (.inr k))), (hx none).symm⟩
  intro d hd
  obtain ⟨p,hp,q,hq,rfl⟩ := AddSubmonoid.mem_sup.mp hd
  obtain ⟨x,hx,e,h⟩ := exact_iff.mp (complete p hp)
  obtain ⟨y,hy,e',h'⟩ := exact_iff.mp (complete' q hq)
  let v : Option (I ⊕ I') → ℕ
    | none => p+q
    | some s => Sum.elim x y s
  apply exact_iff.mpr
  refine ⟨v, ?_, rfl, ?_⟩
  · rintro (_|i|j)
    · exact le_rfl
    · exact (hx i).trans (Nat.le_add_right _ _)
    · exact (hy j).trans (Nat.le_add_left _ _)
  · rintro (_|i|j)
    · exact congrArg₂ (· + ·) e.symm e'.symm
    · exact h i
    · exact h' j

private theorem finite (s : Set ℕ) (hs : s.Finite) (pos : ∀ i ∈ s, 0 < i)
    (ne : s.Nonempty) : Realizes (AddSubmonoid.closure s) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simp at ne
  | @insert a s _ _ ih =>
    have h := single a (pos _ (Set.mem_insert _ _))
    rcases s.eq_empty_or_nonempty with rfl|hs
    · simpa using h
    rw [Set.insert_eq, AddSubmonoid.closure_union]
    exact join h (ih (fun i hi => pos i (Set.mem_insert_of_mem _ hi)) hs)

/-- One finite circuit tests membership exactly and accepts every output
with slack one. Both assertions include output zero. -/
theorem circuit (M : AddSubmonoid ℕ) (hM : M ≠ ⊥) :
    ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ) (T : κ → Fin 3 → ι) (o : ι),
      ∀ d, (Feasible T o d 0 ↔ d ∈ M) ∧ Feasible T o d 1 := by
  obtain ⟨s,eq,fs⟩ := M.fg_iff.mp (Nat.addSubmonoid_fg M)
  let t := s \ {0}
  have same : AddSubmonoid.closure t = M := (AddSubmonoid.closure_sdiff_singleton_zero s).trans eq
  have pos : ∀ i ∈ t, 0 < i := fun _ hi => Nat.pos_of_ne_zero hi.2
  have ne : t.Nonempty := by
    by_contra! he
    exact hM (same.symm.trans (by rw [he, AddSubmonoid.closure_empty]))
  have h := finite t (fs.subset (fun _ h => h.1)) pos ne
  rw [same] at h
  obtain ⟨I,J,fi,fj,u,z,sound,complete⟩ := h
  obtain ⟨m,hm⟩ := ne
  have mem : m ∈ M := same ▸ AddSubmonoid.subset_closure hm
  refine ⟨I,J,fi,fj,u,z,fun d => ⟨⟨?_,complete d⟩,(complete m mem).round (pos m hm) d⟩⟩
  intro hd
  obtain ⟨x,_,rfl,hx⟩ := exact_iff.mp hd
  exact sound x hx

end Multicoloring.Arithmetic
