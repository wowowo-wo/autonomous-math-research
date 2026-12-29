import RankFour.OrbitClass
import RankFour.CommonSigns

/-! Common attainment for arbitrary collections of models. Models with
identical positive attainment sets can be identified for intersections. -/

namespace RankFour.Signed

variable {α β I T : Type} [Finite I] [Finite T] {s : CycleGraph.Data I T}
  {W : β → FreeGroup α} {neg : β → Bool}

/-- A model is represented by its exact feasibility predicate on this graph. -/
def models (s : CycleGraph.Data I T) : Set (ℕ → Prop) :=
  {P | (∃ (K : Type) (_ : Field K), (2 : K) ≠ 0 ∧
          P = fun d => BlockFit K s.adj d (4*d)) ∨
       (∃ (K : Type) (_ : RCLike K), P = fun d => s.Projective K d (4*d))}

def achieved (C : Set (ℕ → Prop)) (d : ℕ) : Prop :=
  d = 0 ∨ ∀ P ∈ C, P d

private theorem single (h : Simultaneous s W neg) {P} (hp : P ∈ models s) :
    ∃ N : AddSubmonoid ℕ, ClosedOdd N ∧ ∀ d, d ∈ N ↔ d = 0 ∨ P d := by
  rcases hp with ⟨K,f,two,rfl⟩ | ⟨K,f,rfl⟩
  · let N : AddSubmonoid ℕ :=
      { carrier := {d | Solvable W neg K d}
        zero_mem' := Solvable.zero
        add_mem' := fun x y => Solvable.add x y }
    refine ⟨N, necessary (W := W) (neg := neg) (F := K) (fun _ => Iff.rfl), ?_⟩
    intro d
    rcases d.eq_zero_or_pos with rfl|pos
    · exact iff_of_true N.zero_mem (Or.inl rfl)
    · simp only [(h.1 K two).2 d _ pos, lt_self_iff_false, false_or, true_and, pos.ne']
      exact Iff.rfl
  · let N : AddSubmonoid ℕ :=
      { carrier := {d | UnitarySolvable W neg K d}
        zero_mem' := UnitarySolvable.zero
        add_mem' := fun x y => UnitarySolvable.add x y }
    refine ⟨N, unitary_necessary (W := W) (neg := neg) (F := K) (fun _ => Iff.rfl), ?_⟩
    intro d
    rcases d.eq_zero_or_pos with rfl|pos
    · exact iff_of_true N.zero_mem (Or.inl rfl)
    · simp only [h.2.1 K d _ pos, lt_self_iff_false, false_or, true_and, pos.ne']
      exact Iff.rfl

/-- Necessity for a collection of any cardinality, on the graph itself. -/
theorem Simultaneous.collection (h : Simultaneous s W neg) {C} (hc : C ⊆ models s) :
    ∃ N : AddSubmonoid ℕ, ClosedOdd N ∧ ∀ d, d ∈ N ↔ achieved C d := by
  classical
  choose S closed eq using fun p : C => single h (hc p.property)
  refine ⟨⨅ p : C, S p, ?_, ?_⟩
  · intro d hd k hk
    simp only [AddSubmonoid.mem_iInf] at hd ⊢
    exact fun p => closed p _ (hd p) k hk
  · intro d
    simp only [AddSubmonoid.mem_iInf, eq]
    by_cases hz : d = 0
    · simp [achieved,hz]
    · simp [achieved,hz,Subtype.forall]

/-- The same graph works for every nonempty collection. -/
theorem universal_collection (N : AddSubmonoid ℕ) (hn : ClosedOdd N) :
    ∃ (X Y : Type) (_ : Finite X) (_ : Finite Y)
      (W : Y → FreeGroup X) (neg : Y → Bool)
      (I T : Type) (_ : Finite I) (_ : Finite T) (s : CycleGraph.Data I T),
      Simultaneous s W neg ∧
      ∀ C : Set (ℕ → Prop), C.Nonempty → C ⊆ models s →
        ∀ d, achieved C d ↔ d ∈ N := by
  obtain ⟨X,Y,fx,fy,W,neg,u⟩ := (classification N).mp hn
  obtain ⟨I,T,fi,ft,s,_,_,h⟩ := simultaneous W neg
  refine ⟨X,Y,fx,fy,W,neg,I,T,fi,ft,s,h,?_⟩
  intro C ne hc d
  rcases d.eq_zero_or_pos with rfl|pos
  · exact iff_of_true (Or.inl rfl) N.zero_mem
  have iff (P) (hp : P ∈ C) : P d ↔ d ∈ N := by
    rcases hc hp with ⟨K,f,two,rfl⟩ | ⟨K,f,rfl⟩
    · simp [(h.1 K two).2 d _ pos, u.1 K two]
    · simp [h.2.1 K d _ pos, u.2 K]
  obtain ⟨P,hp⟩ := ne
  exact ⟨fun a => (iff P hp).mp ((a.resolve_left pos.ne') P hp),
    fun a => Or.inr fun Q hq => (iff Q hq).mpr a⟩

/-- Any common attaining size forces a dyadic eventual period. -/
theorem Simultaneous.collection_tail (h : Simultaneous s W neg) {C}
    (hc : C ⊆ models s) {d} (hd : 0 < d) (ha : achieved C d) :
    ∃ a : ℕ, (∀ n, achieved C n → 2^a ∣ n) ∧
      ∃ m : ℕ, ∀ n ≥ m, achieved C n ↔ 2^a ∣ n := by
  obtain ⟨N,hN,eq⟩ := h.collection hc
  obtain ⟨a,div,_,m,tail⟩ := dyadic_tail N ⟨d,(eq d).mpr ha,hd.ne'⟩ hN
  exact ⟨a,fun n hn => div n ((eq n).mpr hn),m,fun n hn => (eq n).symm.trans (tail n hn)⟩


/-- In particular, every collection attaining six attains twenty. -/
theorem Simultaneous.six_twenty (h : Simultaneous s W neg)
    {C} (hc : C ⊆ models s) (ha : achieved C 6) : achieved C 20 := by
  obtain ⟨N,closed,eq⟩ := h.collection hc
  have odd : Odd 3 := ⟨1,rfl⟩
  have step := closed 6 ((eq 6).mpr ha) 3 odd
  exact (eq 20).mp step

/-- For a finite indexed family, the supremum of the individual exponents
gives the common tail. For a nonempty family it is a maximum. -/
theorem finite_maximum {J : Type} [Fintype J] (P : J → ℕ → Prop) (a : J → ℕ)
    (tail : ∀ i, ∃ m : ℕ, ∀ n ≥ m, P i n ↔ 2^(a i) ∣ n) :
    ∃ m : ℕ, ∀ n ≥ m, (∀ i, P i n) ↔ 2^(Finset.univ.sup a) ∣ n := by
  classical
  choose t ht using tail
  refine ⟨Finset.univ.sup t, ?_⟩
  intro n big
  have eq (i : J) := ht i n ((Finset.le_sup (f := t) (Finset.mem_univ i)).trans big)
  constructor
  · intro all
    by_cases emp : (Finset.univ : Finset J).Nonempty
    · obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup _ emp a
      rw [hi]
      exact (eq i).mp (all i)
    · rw [Finset.not_nonempty_iff_eq_empty.mp emp]
      simp
  · intro div i
    exact (eq i).mpr (dvd_trans (pow_dvd_pow 2 (Finset.le_sup (f := a)
      (Finset.mem_univ i))) div)

end RankFour.Signed
