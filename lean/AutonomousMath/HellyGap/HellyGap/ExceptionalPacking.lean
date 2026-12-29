import HellyGap.ExceptionalDoubleLog
import Mathlib.Data.Fintype.Powerset

/-! # Dependence on the ratio of the order to the error

Choose centers of mutual distance greater than `2*b`. For each center
a shortest path to another center supplies `b+1` distinct nearby points.
This allows a cover with at most the order divided by `b+1` centers,
unless one center already suffices.
-/

namespace HellyGap

variable {V : Type} [Finite V] {G : SimpleGraph V} {a T J : ℕ}

private theorem packing_bound (hg : G.Connected) (P : Finset V) (b : ℕ)
    (sep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → 2*b < G.dist x y) (two : 1 < P.card) :
    P.card * (b+1) ≤ Nat.card V := by
  classical
  have far (p : ↥P) : ∃ q ∈ P, p.val ≠ q := by
    by_contra no
    have eq (q : V) (hq : q ∈ P) : p.val = q :=
      Classical.byContradiction (fun ne => no ⟨q,hq,ne⟩)
    exact two.not_ge (Finset.card_le_one.mpr (fun q hq r hr => (eq q hq).symm.trans (eq r hr)))
  have step (p : ↥P) (i : Fin (b+1)) : ∃ v, G.dist p.val v = i.val := by
    obtain ⟨q, hq, neq⟩ := far p
    have big := sep _ p.property q hq neq
    obtain ⟨v, hv, hqv⟩ := split_distance hg (p := p.val) (q := q)
      (a := i.val) (b := G.dist p.val q - i.val) (by omega)
    rw [SimpleGraph.dist_comm] at hqv
    have := hg.dist_triangle (u := p.val) (v := v) (w := q)
    exact ⟨v, by omega⟩
  choose f hf using step
  let F : ↥P × Fin (b+1) → V := fun x => f x.1 x.2
  have inj : Function.Injective F := by
    rintro ⟨p,i⟩ ⟨q,j⟩ eq
    change f p i = f q j at eq
    have hi := hf p i
    rw [eq] at hi
    have hj := hf q j
    have pq : p = q := by
      apply Subtype.ext
      by_contra ne
      have large := sep _ p.property _ q.property ne
      have d := hg.dist_triangle (u := p.val) (v := f q j) (w := q.val)
      rw [SimpleGraph.dist_comm] at hj
      omega
    subst q
    exact Prod.ext rfl (Fin.ext (hi.symm.trans hj))
  let := Fintype.ofFinite V
  have card := Fintype.card_le_of_injective F inj
  rw [Nat.card_eq_fintype_card]
  simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] using card

/-- A small cover by graph balls. -/
theorem packed_cover (hg : G.Connected) (b : ℕ) :
    ∃ P : Finset V, (∀ y, ∃ p ∈ P, G.dist y p ≤ 2*b) ∧
      P.card ≤ max 1 (Nat.card V / (b+1)) := by
  classical
  let := Fintype.ofFinite V
  let sep (P : Finset V) := ∀ x ∈ P, ∀ y ∈ P, x ≠ y → 2*b < G.dist x y
  let sets := Finset.univ.filter sep
  have ne : sets.Nonempty := ⟨∅, by simp [sets, sep]⟩
  obtain ⟨P, hP, maximal⟩ := sets.exists_max_image Finset.card ne
  have good := (Finset.mem_filter.mp hP).2
  refine ⟨P, ?_, ?_⟩
  · intro y
    by_contra no
    have apart (p : V) (hp : p ∈ P) : 2*b < G.dist y p :=
      Nat.lt_of_not_ge (fun le => no ⟨p,hp,le⟩)
    have fresh : y ∉ P := fun h => no ⟨y, h, by simp⟩
    have large : insert y P ∈ sets := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro p hp q hq neq
      rcases Finset.mem_insert.mp hp with rfl | hp2 <;>
        rcases Finset.mem_insert.mp hq with rfl | hq2
      · exact (neq rfl).elim
      · exact apart _ hq2
      · rw [SimpleGraph.dist_comm]; exact apart _ hp2
      · exact good _ hp2 _ hq2 neq
    have hle := maximal _ large
    rw [Finset.card_insert_of_notMem fresh] at hle
    omega
  · by_cases two : 1 < P.card
    · exact le_max_of_le_right ((Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr
        (packing_bound hg P b good two))
    · omega

/-- Upper bound of Theorem 1.2, with the two error parameters separated. -/
theorem helly_gap_packed (hg : G.Connected) (tr : ThreeBalls G T) (eq : EqualRadius G J)
    (ha : 0 < a) :
    hellyGap G ≤ T + (3*Nat.clog 2 (Nat.clog 2 (Nat.card V / a))+4)*(2*T+J) + 4*(a-1) := by
  obtain ⟨P, cover, size⟩ := packed_cover hg (a-1)
  rw [Nat.sub_add_cancel ha] at size
  let n := Nat.clog 2 (Nat.clog 2 (Nat.card V / a))
  have bound : P.card ≤ 2^(2^n) := by
    refine size.trans (max_le (Nat.pow_pos (by decide)) ?_)
    exact (Nat.le_pow_clog (by decide : 1 < 2) _).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_pow_clog (by decide : 1 < 2) _))
  have high := hellyGap_le (double_log_cover hg tr eq P cover bound)
  rw [← Nat.mul_assoc 2 2 (a-1)] at high
  exact high

/-- If both tests have error at most `a`, the upper bound is of order
`a` times the double logarithm of the order divided by `a`. -/
theorem helly_gap_double_log (hg : G.Connected) (ha : 0 < a)
    (tr : ThreeBalls G a) (eq : EqualRadius G a) :
    hellyGap G ≤ (9*Nat.clog 2 (Nat.clog 2 (Nat.card V / a))+17)*a := by
  have high := helly_gap_packed hg tr eq ha
  rw [show 2*a+a = a+a+a by omega] at high
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc] at high ⊢
  omega

end HellyGap
