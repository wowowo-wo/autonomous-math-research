import DeckOne.Deviation

/-! A sparse rectangle costs a linear number of bits even under a moderate
bias of the free edges. All estimates use integer weights. -/
namespace DeckOne
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {q t x y M r : ℕ}

theorem thin_weight (small : 16*t ≤ r) (close : 4*y ≤ 5*x) :
    2^t * choices r (r/8) * y^r ≤ (x+y)^r := by
  have h : 2^t * 3^(r/8) * 4^r ≤ 5^r := by
    apply (Nat.pow_le_pow_iff_left (n := 16) (by decide)).mp
    rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul]
    calc
      _ ≤ 2^r * 3^(2*r) * 4^(r*16) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul
          (Nat.pow_le_pow_right (by decide) (by omega))
          (Nat.pow_le_pow_right (by decide) (by omega)))
      _ = (2 * 3^2 * 4^16)^r := by rw [mul_pow,mul_pow,← pow_mul,← pow_mul,mul_comm 16]
      _ ≤ (5^16)^r := Nat.pow_le_pow_left (by decide) _
      _ = _ := by rw [← pow_mul,mul_comm 16]
  have w := Box.weighted (J := r/8) (q := r) (show 1 ≤ 3 by decide)
  rw [one_pow,one_mul] at w
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 3^r)
  calc
    _ = 2^t*(choices r (r/8) * 3^r)*y^r := by ac_rfl
    _ ≤ 2^t*((1+3)^r*3^(r/8))*y^r := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ w)
    _ = 2^t * 3^(r/8) * 4^r * y^r := by rw [show (1+3:ℕ) = 4 by decide]; ac_rfl
    _ ≤ 5^r*y^r := Nat.mul_le_mul_right _ h
    _ ≤ _ := by
      rw [← mul_pow,← mul_pow]
      apply Nat.pow_le_pow_left
      omega

theorem pad_weight (hy : x ≤ y) (h : r ≤ q) :
    choices r M * (x^M * y^q) ≤ (x+y)^r * y^M * y^(q-r) := by
  rw [show y^q = y^r*y^(q-r) by rw [← pow_add, Nat.add_sub_of_le h],← mul_assoc (x^M),
    ← mul_assoc (choices r M)]
  exact Nat.mul_le_mul_right _ (Box.weighted hy)

theorem dim_weight (hy : x ≤ y) (close : y ≤ 2*x) (small : r + 2*t ≤ q) :
    2^t * choices r M * (x^M*y^q) ≤ (x+y)^q*y^M := by
  rw [mul_assoc]
  apply (Nat.mul_le_mul_left _ (pad_weight hy (by omega : r ≤ q))).trans
  have pay : 2^t*y^(q-r) ≤ (x+y)^(q-r) := by
    let j := q-r-2*t
    have dim : q-r = 2*t+j := by unfold j; omega
    have move : 2*y^2 ≤ (x+y)^2 := by nlinarith [Nat.mul_le_mul_right y close]
    rw [dim,pow_add,pow_add,pow_mul,pow_mul,← mul_assoc,← mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left move _) (Nat.pow_le_pow_left (by omega) _)
  calc
    _ = ((x+y)^r * (2^t*y^(q-r))) * y^M := by ac_rfl
    _ ≤ _ := by
      apply Nat.mul_le_mul_right
      apply (Nat.mul_le_mul_left _ pay).trans
      rw [← pow_add,Nat.add_sub_of_le (by omega : r ≤ q)]

theorem small_sets {X : Type} [DecidableEq X] (Z : Finset X) (m : ℕ) :
    ((range (m+1)).biUnion fun j => powersetCard j Z).card ≤ choices Z.card m :=
  card_biUnion_le.trans (sum_le_sum fun j _ => by rw [card_powersetCard])

variable {V I : Type} [Fintype V] {c : Cell (Sym2 V)}
variable {G : I → SimpleGraph V} {F : Finset I} {U : Finset (Sym2 V)}

theorem cell_capacity (inj : Function.Injective G) (fixed : ∀ i ∈ F, InCell (G i) c)
    (cap : ∀ i ∈ F, (G i).edgeFinset.card ≤ M) :
    F.card ≤ choices c.1.card M := by
  apply le_trans _ (small_sets c.1 M)
  apply card_le_card_of_injOn (fun i => c.1 ∩ (G i).edgeFinset)
  · intro i hi
    have l := (card_le_card (show c.1 ∩ (G i).edgeFinset ⊆ (G i).edgeFinset from inter_subset_right)).trans (cap i hi)
    exact mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le l),
      mem_powersetCard.mpr ⟨inter_subset_left,rfl⟩⟩
  intro i hi j hj eq
  exact inj (agree_cell (fixed i hi) (fixed j hj) fun z hz => by
    simpa [hz] using Finset.ext_iff.mp eq z)

theorem thin_penalty (inj : Function.Injective G) (fixed : ∀ i ∈ F, InCell (G i) c)
    (sub : U ⊆ c.1) (many : 16*t ≤ U.card)
    (sparse : ∀ i ∈ F, 8*(U ∩ (G i).edgeFinset).card ≤ U.card)
    (hy : x ≤ y) (close : 4*y ≤ 5*x) (hq : c.1.card ≤ q)
    (cap : ∀ i ∈ F, (G i).edgeFinset.card ≤ M) :
    2^t * F.card * (x^M*y^q) ≤ (x+y)^q*y^M := by
  let B := fun (Z : Finset (Sym2 V)) m => (range (m+1)).biUnion fun j => powersetCard j Z
  have valid (i : I) (hi : i ∈ F) : U ∩ (G i).edgeFinset ∈ B U (U.card/8) := by
    have l := sparse i hi
    exact mem_biUnion.mpr ⟨_,mem_range.mpr (by omega :
        (U ∩ (G i).edgeFinset).card < _),mem_powersetCard.mpr ⟨inter_subset_left,rfl⟩⟩
  let Z := c.1 \ U
  have h : F.card ≤ (B U (U.card/8) ×ˢ B Z M).card := by
    apply card_le_card_of_injOn (fun i => (U ∩ (G i).edgeFinset,Z ∩ (G i).edgeFinset))
    · intro i hi
      have l := (card_le_card (show Z ∩ (G i).edgeFinset ⊆ (G i).edgeFinset from inter_subset_right)).trans (cap i hi)
      exact mem_product.mpr ⟨valid i hi,mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le l),
        mem_powersetCard.mpr ⟨inter_subset_left,rfl⟩⟩⟩
    intro i hi j hj eq
    obtain ⟨a,b⟩ := Prod.mk.inj eq
    apply inj
    apply agree_cell (fixed i hi) (fixed j hj)
    intro z hz
    by_cases hu : z ∈ U
    · simpa [hu] using Finset.ext_iff.mp a z
    · simpa [Z,hu,hz] using Finset.ext_iff.mp b z
  rw [card_product] at h
  have cc := h.trans (Nat.mul_le_mul (small_sets _ _) (small_sets _ _))
  have split : Z.card + U.card ≤ q := (card_sdiff_add_card_eq_card sub).trans_le hq
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cc)).trans
  rw [← mul_assoc (2^t),mul_assoc (2^t * choices U.card (U.card/8))]
  have w := pad_weight (M := M) hy (by omega : Z.card ≤ q)
  apply (Nat.mul_le_mul_left _ w).trans
  let j := q-Z.card-U.card
  have dim : q-Z.card = U.card+j := by unfold j; omega
  rw [dim,pow_add]
  calc
    _ = (2^t*choices U.card (U.card/8)*y^U.card) * ((x+y)^Z.card*y^j)*y^M := by ac_rfl
    _ ≤ (x+y)^U.card * ((x+y)^Z.card*(x+y)^j)*y^M :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (thin_weight many close)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))
    _ = _ := by rw [← pow_add,← pow_add,show U.card + (Z.card+j) = q by unfold j; omega]

end
end DeckOne
