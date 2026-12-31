import RootedBallCounts.UpperMinorLabels

/-!
The external decomposition input is stated in the edge form used here.
The support can be finite since there are finitely many partitions.
-/
namespace RootedBallCounts.Pieces
open Finset SimpleGraph
noncomputable section
open scoped Classical
variable {V D X : Type*} [Fintype V] {G : SimpleGraph V} {R k : ℕ} {α : ℝ}

def arcs (G : SimpleGraph V) : Finset (V × V) := univ.filter fun p => G.Adj p.1 p.2

structure Padding (G : SimpleGraph V) (R : ℕ) (α : ℝ) where
  J : Type
  [finite : Fintype J]
  p : J → Partition G V R
  w : J → ℝ
  nn : ∀ j, 0 ≤ w j
  mass : ∑ j, w j = 1
  split : ∀ x y, G.Adj x y → (∑ j, if (p j).part x ≠ (p j).part y then w j else 0) ≤ α


theorem inexpensive (P : Padding G R α) :
    ∃ j, ((cut G (P.p j).part).card : ℝ) ≤ (arcs G).card * α := by
  let _ := P.finite
  let f := fun (j : P.J) (e : V × V) =>
    if (P.p j).part e.1 ≠ (P.p j).part e.2 then P.w j else 0
  have row (j : P.J) :
      ∑ e ∈ arcs G, f j e = ((cut G (P.p j).part).card : ℝ) * P.w j := by
    unfold f
    rw [← sum_filter, sum_const, nsmul_eq_mul, arcs, filter_filter]
    rfl
  have bd : ∑ j, ((cut G (P.p j).part).card : ℝ) * P.w j ≤
      ∑ j, ((arcs G).card * α) * P.w j := by
    simp_rw [← row]
    rw [sum_comm, ← mul_sum, P.mass, mul_one]
    have h := sum_le_sum (s := arcs G) (fun e he => P.split e.1 e.2 (mem_filter.mp he).2)
    rw [sum_const, nsmul_eq_mul] at h
    exact h
  have hp : ∃ j, 0 < P.w j := by
    by_contra! fail
    have h := sum_nonpos (s := univ) (fun j _ => fail j)
    rw [P.mass] at h
    exact one_pos.not_ge h
  obtain ⟨j,hj⟩ := hp
  by_contra! bad
  have lt := sum_lt_sum (s := univ)
    (fun i _ => mul_le_mul_of_nonneg_right (bad i).le (P.nn i))
    ⟨j,mem_univ _,mul_lt_mul_of_pos_right (bad j) hj⟩
  exact (not_lt_of_ge bd) lt

theorem padded_dictionary [Fintype X] [Fintype D] [Nonempty V]
    (E : X → SimpleGraph V) (distinct : ∀ i j, Nonempty (E i ≃g E j) → i = j)
    (K : D → SimpleGraph V) (U : D → Set V) (allow : ∀ i, Allowed (E i) R K U)
    (rp : 0 < R) (big : ∀ i, substantial (E i) R)
    (pads : ∀ i, Nonempty (Padding (E i) R α))
    (sparse : ∀ i, ((arcs (E i)).card : ℝ) * α ≤ k)
    (b : ℕ) (hb : min (Fintype.card V) (k + Fintype.card V / R) ≤ b) :
    Fintype.card X ≤ (Fintype.card D * Fintype.card V + 1)^b *
      ((b * (Fintype.card V * Fintype.card V) + 1)^k *
        (b * Fintype.card V * (b * Fintype.card V) + 1)^k) := by
  apply partition_dictionary E distinct allow
  intro i
  obtain ⟨P⟩ := pads i
  obtain ⟨j,hj⟩ := inexpensive P
  have small : (cut (E i) (P.p j).part).card ≤ k := Nat.cast_le.mp (hj.trans (sparse i))
  have cap := (le_min (card_image_le.trans (card_univ.le))
    ((label_bound (P.p j).part (big i) rp).trans (Nat.add_le_add small (Nat.le_refl _)))).trans hb
  obtain ⟨t,eq⟩ := relabel (P.p j) cap
  exact ⟨t,by rw [eq]; exact small⟩

end
end RootedBallCounts.Pieces
