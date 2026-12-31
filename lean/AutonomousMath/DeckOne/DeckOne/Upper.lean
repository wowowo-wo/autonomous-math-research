import DeckOne.Count
import DeckOne.Book
import DeckOne.Chart
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Ring

/-! An explicit bound for graphs compatible with a list of rooted
radius-one cards. The family may be labeled and graphs may be disconnected. -/

namespace DeckOne
open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {V I J : Type} [Fintype V] [Fintype I] [Fintype J]

theorem edge_limit (G : SimpleGraph V) (d : ℕ) (h : ∀ x, G.degree x ≤ d) :
    G.edgeFinset.card ≤ Fintype.card V*d/2 := by
  have s := sum_le_sum (s := (univ : Finset V)) (fun x _ => h x)
  rw [sum_degrees_eq_twice_card_edges,sum_const_nat (fun _ _ => rfl),card_univ] at s
  omega

theorem links_size (V : Type) [Fintype V] : (links V).card = (Fintype.card V).choose 2 := by
  rw [← Sym2.card_subtype_not_diag,Fintype.card_subtype]
  rfl

theorem links_bound (V : Type) [Fintype V] : (links V).card ≤ (Fintype.card V)^2 := by
  rw [links_size,Nat.choose_two_right,pow_two]
  exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

def overhead (n : ℕ) := (n^6+1)^(36*n*(n.sqrt+1))

theorem growth_limit {n a : ℕ} (h : 6 ≤ n) (ha : a ≤ n^2) :
    (a*n^4+1)^(a*(3*(n.sqrt+1))/(n/6)) ≤ overhead n := by
  have b : n ≤ 12*(n/6) := by omega
  have p : a*n^4+1 ≤ n^6+1 := calc
    _ ≤ n^2*n^4+1 := Nat.add_le_add_right (Nat.mul_le_mul_right _ ha) _
    _ = _ := by ring
  refine (Nat.pow_le_pow_left p _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) ?_)
  apply Nat.div_le_of_le_mul
  calc
    _ ≤ (n*n)*(3*(n.sqrt+1)) := Nat.mul_le_mul_right _ (by simpa [pow_two] using ha)
    _ ≤ (12*(n/6)*n)*(3*(n.sqrt+1)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ b)
    _ = _ := by ring

theorem list_count (G : I → SimpleGraph V) (C : J → RootCard)
    (size : Fintype.card J ≤ Fintype.card V)
    (fit : ∀ i x, ∃ j, Fits (G i) x (C j))
    (inj : Function.Injective G) (large : 6 ≤ Fintype.card V)
    (m : ℕ) (edges : ∀ i, (G i).edgeFinset.card ≤ m) :
    Fintype.card I ≤ overhead (Fintype.card V) * choices (Fintype.card V^2/4) m := by
  obtain ⟨D,hD⟩ := chartData G C size fit
  have s : Sparse D univ (links V) m := by
    intro i _
    refine (card_le_card ?_).trans (edges i)
    intro e he
    exact mem_edgeFinset.mpr ((hD i e).mp (mem_filter.mp he).2)
  have sep : ∀ i ∈ (univ : Finset I), ∀ j ∈ (univ : Finset I),
      (∀ x ∈ links V, D.yes i x ↔ D.yes j x) → i = j := by
    intro i _ j _ h
    apply inj
    apply edgeSet_injective
    ext e
    by_cases hd : e.IsDiag
    · exact iff_of_false (fun p => (G i).not_isDiag_of_mem_edgeSet p hd)
        (fun p => (G j).not_isDiag_of_mem_edgeSet p hd)
    rw [← hD,← hD]
    exact h e (mem_filter.mpr ⟨mem_univ _,hd⟩)
  have scale : Fintype.card V / 6 ≤ ((Fintype.card V).sqrt+1)*((Fintype.card V).sqrt+1) :=
    (Nat.div_le_self _ _).trans (Nat.lt_succ_sqrt _).le
  have r := count D univ (rich_triangle V) scale (by omega) s sep
  rw [card_univ,chartCard] at r
  exact r.trans (Nat.mul_le_mul_right _ (growth_limit large (links_bound V)))

theorem list_degree (G : I → SimpleGraph V) (C : J → RootCard)
    (size : Fintype.card J ≤ Fintype.card V)
    (fit : ∀ i x, ∃ j, Fits (G i) x (C j))
    (inj : Function.Injective G) (large : 6 ≤ Fintype.card V)
    (d : ℕ) (degree : ∀ i x, (G i).degree x ≤ d) :
    Fintype.card I ≤ overhead (Fintype.card V) *
      choices (Fintype.card V^2/4) (Fintype.card V*d/2) :=
  list_count G C size fit inj large _ fun i => edge_limit (G i) d (degree i)

theorem list_unrestricted (G : I → SimpleGraph V) (C : J → RootCard)
    (size : Fintype.card J ≤ Fintype.card V)
    (fit : ∀ i x, ∃ j, Fits (G i) x (C j))
    (inj : Function.Injective G) (large : 6 ≤ Fintype.card V) :
    Fintype.card I ≤ overhead (Fintype.card V) * 2^(Fintype.card V^2/4) := by
  have r := list_count G C size fit inj large (links V).card fun i =>
    card_le_card (fun e he => mem_filter.mpr ⟨mem_univ _,
      (G i).not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp he)⟩)
  exact r.trans (Nat.mul_le_mul_left _ (choices_le _ _))

end
end DeckOne
