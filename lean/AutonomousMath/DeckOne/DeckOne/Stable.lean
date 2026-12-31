import DeckOne.Book

/-! A neighborhood cut for an edge set with small triangle links.
We count both other sides of each triangle incident to an edge. -/
namespace DeckOne
open Finset
open scoped Classical
noncomputable section

variable {V : Type} {U : Finset (Sym2 V)}

def internal (U : Finset (Sym2 V)) (S : Finset V) :=
  U.filter fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S)

@[simp] lemma mem_internal {S : Finset V} {x y : V} :
    s(x,y) ∈ internal U S ↔ s(x,y) ∈ U ∧ (x ∈ S ↔ y ∈ S) := by
  unfold internal
  rw [mem_filter]
  refine and_congr_right fun _ => ⟨fun h => h x (Sym2.mem_mk_left ..) y (Sym2.mem_mk_right ..), ?_⟩
  intro h a ha b hb
  rcases Sym2.mem_iff.mp ha with rfl | rfl <;> rcases Sym2.mem_iff.mp hb with rfl | rfl <;>
    first | exact Iff.rfl | exact h | exact h.symm

lemma internal_subset (U : Finset (Sym2 V)) (S : Finset V) : internal U S ⊆ U :=
  filter_subset _ _

namespace Book
variable [Fintype V]

lemma twice_common (hu : U ⊆ links V) {x y : V} (he : s(x,y) ∈ U) :
    2 * c U x y ≤ (U.filter fun f => ∃ g ∈ U, triangle s(x,y) f g).card := by
  have hne {a b : V} (h : s(a,b) ∈ U) : a ≠ b :=
    fun hh => (mem_filter.mp (hu h)).2 (Sym2.mk_isDiag_iff.mpr hh)
  let Z := univ.filter fun z => s(x,z) ∈ U ∧ s(y,z) ∈ U
  have heq : c U x y = Z.card := by
    unfold Z
    rw [card_filter]
    apply sum_congr rfl
    intro z _
    by_cases hx : s(x,z) ∈ U <;> by_cases hy : s(y,z) ∈ U <;> simp [A, hx, hy]
  have hd : Disjoint (Z.map (Sym2.mkEmbedding x)) (Z.map (Sym2.mkEmbedding y)) := by
    rw [disjoint_left]
    intro e h1 h2
    obtain ⟨a, ha, rfl⟩ := mem_map.mp h1
    obtain ⟨b, _, hb⟩ := mem_map.mp h2
    rcases Sym2.eq_iff.mp (show s(y,b) = s(x,a) from hb) with h | h
    · exact hne he h.1.symm
    exact hne (mem_filter.mp ha).2.2 h.1
  rw [heq, two_mul]
  suffices hs : Z.map (Sym2.mkEmbedding x) ∪ Z.map (Sym2.mkEmbedding y) ⊆
      U.filter fun f => ∃ g ∈ U, triangle s(x,y) f g by
    simpa only [card_union_of_disjoint hd, card_map] using card_le_card hs
  intro e h
  rcases mem_union.mp h with h | h
  · obtain ⟨z, hz, rfl⟩ := mem_map.mp h
    obtain ⟨hx, hy⟩ := (mem_filter.mp hz).2
    exact mem_filter.mpr ⟨hx, s(y,z), hy, x,y,z, hne he, hne hx, hne hy, rfl, rfl, rfl⟩
  · obtain ⟨z, hz, rfl⟩ := mem_map.mp h
    obtain ⟨hx, hy⟩ := (mem_filter.mp hz).2
    exact mem_filter.mpr ⟨hy, s(x,z), hx, y,x,z, (hne he).symm, hne hy, hne hx,
      Sym2.eq_swap, rfl, rfl⟩

def neighborhood (U : Finset (Sym2 V)) (z : V) := univ.filter fun x => s(x,z) ∈ U

lemma internal_sum (hu : U ⊆ links V) :
    ∑ z, (internal U (neighborhood U z)).card * 2 = W U (w U) := by
  have hh (z : V) : (internal U (neighborhood U z)).card * 2 =
      ∑ x, ∑ y, A U x y * (if A U x z = A U y z then 1 else (0 : ℕ)) := by
    rw [mul_comm, ← degree_sum (internal U (neighborhood U z)) ((internal_subset U _).trans hu)]
    unfold d
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases hx : s(x,z) ∈ U <;> by_cases hy : s(y,z) ∈ U <;> simp [A, neighborhood, hx, hy]
  simp_rw [hh]
  unfold W w
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  simp only [mul_sum]

lemma few_triangles (hn : 0 < Fintype.card V) (hu : U ⊆ links V)
    (h : ∀ e ∈ U, (U.filter fun f => ∃ g ∈ U, triangle e f g).card < Fintype.card V / 6) :
    4 * W U (c U) ≤ W U (w U) := by
  have hb : 12 * W U (fun x y => c U x y * w U x y) ≤ Fintype.card V * W U (w U) := by
    rw [← W_mul, ← W_mul]
    unfold W
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    by_cases he : s(x,y) ∈ U
    · have hle : 12 * c U x y ≤ Fintype.card V := by
        have hh := (twice_common hu he).trans_lt (h _ he)
        omega
      dsimp only
      rw [← mul_assoc 12]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hle)
    simp [A, he]
  apply Nat.le_of_mul_le_mul_left _ hn
  rw [mul_left_comm _ 4]
  have ht := triple U
  omega

lemma average_bound (hn : 0 < Fintype.card V) (hu : U ⊆ links V)
    (hc : 4 * W U (c U) ≤ W U (w U)) :
    W U (w U) + Fintype.card V * (4 * U.card) ≤ Fintype.card V * Fintype.card V ^ 2 := by
  have hb := W_balance U
  have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset V) (fun _ => (1 : ℕ)) (d U)
  simp only [one_mul, one_pow, sum_const, card_univ, smul_eq_mul, mul_one] at hcs
  rw [degree_sum U hu] at hb hcs
  have ha : W U (w U) + 4 * (∑ x, d U x ^ 2) ≤ 4 * U.card * Fintype.card V := by
    rw [mul_assoc 2 U.card] at hb
    rw [mul_assoc 4 U.card]
    omega
  apply Nat.le_of_mul_le_mul_left _ hn
  have hsq := two_mul_le_add_sq (4 * U.card) (Fintype.card V ^ 2)
  nlinarith only [hcs, Nat.mul_le_mul_left (Fintype.card V) ha, hsq]

lemma neighborhood_cut (hn : 0 < Fintype.card V) (hu : U ⊆ links V)
    (hc : 4 * W U (c U) ≤ W U (w U)) :
    ∃ z : V, (internal U (neighborhood U z)).card * 2 + 4 * U.card ≤ Fintype.card V ^ 2 := by
  have hs : ∑ z, ((internal U (neighborhood U z)).card * 2 + 4 * U.card) ≤
      ∑ _z : V, Fintype.card V ^ 2 := by
    rw [sum_add_distrib, internal_sum hu, sum_const, sum_const, card_univ, smul_eq_mul, smul_eq_mul]
    exact average_bound hn hu hc
  have := Fintype.card_pos_iff.mp hn
  obtain ⟨z, _, hz⟩ := exists_le_of_sum_le univ_nonempty hs
  exact ⟨z, hz⟩

end Book

variable [Fintype V]

theorem stable_sixth (hn : 12 ≤ Fintype.card V) (hu : U ⊆ links V)
    (h : ∀ e ∈ U, (U.filter fun f => ∃ g ∈ U, triangle e f g).card < Fintype.card V / 6) :
    U.card ≤ Fintype.card V ^ 2 / 4 ∧
    ∃ S : Finset V, (internal U S).card * 2 + 4 * U.card ≤ Fintype.card V ^ 2 := by
  have hp : 0 < Fintype.card V := by omega
  obtain ⟨z, hz⟩ := Book.neighborhood_cut hp hu (Book.few_triangles hp hu h)
  exact ⟨by omega, Book.neighborhood U z, hz⟩

theorem stable (hn : 12 ≤ Fintype.card V) (hu : U ⊆ links V)
    (h : ∀ e ∈ U, (U.filter fun f => ∃ g ∈ U, triangle e f g).card < Fintype.card V / 12) :
    U.card ≤ Fintype.card V ^ 2 / 4 ∧
    ∃ S : Finset V, (internal U S).card * 2 + 4 * U.card ≤ Fintype.card V ^ 2 := by
  apply stable_sixth hn hu
  intro e he
  exact (h e he).trans_le (by omega)

end
end DeckOne
