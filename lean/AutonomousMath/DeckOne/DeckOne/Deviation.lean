import DeckOne.Thin

/-! A count for subfamilies in which every graph has either one informative
card or a sparse set of free pairs in a specified collection. -/
namespace DeckOne
open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [Fintype I]
variable {G : I → SimpleGraph V} {t : ℕ} {F : Finset I} {c : Cell (Sym2 V)}

def Heavy (G : SimpleGraph V) (U : Finset (Sym2 V)) (t : ℕ) :=
  ∃ x : V, t ≤ (U.filter fun e => ∀ y ∈ e, G.Adj x y).card

def Thin (G : SimpleGraph V) (U : Finset (Sym2 V)) (t : ℕ) :=
  4*t ≤ U.card ∧ 8*(U ∩ G.edgeFinset).card ≤ U.card

def fees (n : ℕ) := n*(n+1)^n + 2^n

omit [Fintype I] in
theorem cell_deviation (inj : Function.Injective G) (fixed : ∀ i ∈ F, InCell (G i) c)
    (R : Finset V → Finset (Sym2 V)) (sub : ∀ A, R A ⊆ c.1)
    (alt : ∀ i ∈ F, Heavy (G i) c.1 t ∨ ∃ A, Thin (G i) (R A) t)
    (heavy : ∀ H ⊆ F, (∀ i ∈ H, Heavy (G i) c.1 t) →
      2^t*H.card ≤ Fintype.card V * (Fintype.card V+1)^Fintype.card V * 2^c.1.card) :
    2^t * F.card ≤ fees (Fintype.card V) * 2^c.1.card := by
  let H := F.filter fun i => Heavy (G i) c.1 t
  let J := fun A => F.filter fun i => Thin (G i) (R A) t
  have cover : F ⊆ H ∪ univ.biUnion J := by
    intro i hi
    rcases alt i hi with h|⟨A,h⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,h⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨A,mem_univ _,mem_filter.mpr ⟨hi,h⟩⟩)
  have first := heavy H (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)
  have second (A : Finset V) : 2^t*(J A).card ≤ 2^c.1.card := by
    by_cases w : (J A).Nonempty
    · obtain ⟨i,hi⟩ := w
      have a : Thin (G i) (R A) t := (mem_filter.mp hi).2
      exact thin_size inj (fun j hj => fixed j (mem_filter.mp hj).1)
        (sub A) a.1 (fun _ h => (mem_filter.mp h).2.2)
    · simp [not_nonempty_iff_eq_empty.mp w]
  have all := sum_le_sum (s := (univ : Finset (Finset V))) (fun A _ => second A)
  rw [← mul_sum,sum_const_nat (fun _ _ => rfl),card_univ,Fintype.card_finset] at all
  apply (Nat.mul_le_mul_left _ ((card_le_card cover).trans (card_union_le _ _))).trans
  rw [mul_add,fees,add_mul]
  exact Nat.add_le_add first ((Nat.mul_le_mul_left _ card_biUnion_le).trans all)

theorem cover_deviation {n : ℕ} (W : Finset (Cell (Sym2 V)))
    (few : W.card ≤ overhead n) (cov : ∀ i, ∃ c ∈ W, InCell (G i) c)
    (each : ∀ c ∈ W, ∀ H : Finset I, (∀ i ∈ H, InCell (G i) c) →
      2^t * H.card ≤ fees n * 2^(n^2/4)) :
    2^t * Fintype.card I ≤ overhead n * fees n * 2^(n^2/4) := by
  let J := fun c => univ.filter fun i => InCell (G i) c
  have sub : univ ⊆ W.biUnion J := by
    intro i _
    obtain ⟨c,hc,h⟩ := cov i
    exact mem_biUnion.mpr ⟨c,hc,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have all := sum_le_sum (s := W) (fun c hc =>
    each c hc (J c) (fun _ h => (mem_filter.mp h).2))
  rw [← mul_sum,sum_const_nat (fun _ _ => rfl)] at all
  rw [← card_univ,mul_assoc (overhead n)]
  exact (Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)).trans
    (all.trans (Nat.mul_le_mul_right _ few))

end
end DeckOne
