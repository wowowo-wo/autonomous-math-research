import DeckOne.Thin
import DeckOne.TiltWeight

/-! A low-density penalty for graphs with many internal edges of a cut.
Each internal true bit earns a factor 5/4. A forced internal edge earns the
same factor from the bias toward false answers. -/
namespace DeckOne
open SimpleGraph Finset
open scoped Classical
noncomputable section

namespace Tilt
variable {X I : Type} {F : Finset I} {R B : Finset X} {f : I → Finset X × Finset X}
  {q t M x y : ℕ}

lemma tally (hinj : Set.InjOn f ↑F) (hmaps : ∀ i ∈ F, f i ∈ R.powerset ×ˢ B.powerset)
    (hp : 0 < x) (low : 5*x ≤ 4*y)
    (room : R.card ≤ 2*(q-(R.card+B.card))+2) (hq : R.card+B.card ≤ q)
    (far : ∀ i ∈ F, 4*t + (f i).2.card ≤ M)
    (cap : ∀ i ∈ F, (f i).1.card + (f i).2.card ≤ M) :
    2^t * F.card * (x^M*y^q) ≤ 4 * ((x+y)^q * y^M) := by
  let e := q - (R.card + B.card)
  let w : Finset X × Finset X → ℕ := fun p => weight R.card B.card x y p.1.card p.2.card
  have he : q = R.card + B.card + e := (Nat.add_sub_of_le hq).symm
  have hl (i : I) (hi : i ∈ F) :
      2^t * (x^M * y^q) * 4^R.card ≤ w (f i) * (y^e * y^M) := by
    obtain ⟨ha, hb⟩ := mem_product.mp (hmaps i hi)
    exact lower low (card_le_card (mem_powerset.mp ha)) (card_le_card (mem_powerset.mp hb))
      (cap i hi) (far i hi) he
  have hs : F.image f ⊆ R.powerset ×ˢ B.powerset := by
    intro p h
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    exact hmaps i hi
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 4^R.card)
  calc
    _ = ∑ _i ∈ F, 2^t * (x^M * y^q) * 4^R.card := by rw [sum_const, smul_eq_mul]; ring
    _ ≤ ∑ i ∈ F, w (f i) * (y^e * y^M) := sum_le_sum hl
    _ = (∑ p ∈ F.image f, w p) * (y^e * y^M) := by rw [sum_image hinj, sum_mul]
    _ ≤ (∑ p ∈ R.powerset ×ˢ B.powerset, w p) * (y^e * y^M) :=
      Nat.mul_le_mul_right _ (sum_le_sum_of_subset hs)
    _ = ((5*x+4*y)^R.card * (x+y)^B.card) * y^e * y^M := by
      unfold w
      rw [total, ← mul_assoc]
    _ ≤ (4 * (x+y)^q * 4^R.card) * y^M := Nat.mul_le_mul_right _ (upper hp room he)
    _ = _ := by ring

lemma transfer {V : Type} {P Q : Finset (Sym2 V)} {S : Finset V} {e : Sym2 V}
    (hp : e ∈ internal P S) (hq : e ∈ Q) : e ∈ internal Q S :=
  mem_filter.mpr ⟨hq, (mem_filter.mp hp).2⟩

end Tilt

variable {V I : Type} [Fintype V] {G : I → SimpleGraph V} {F : Finset I}

theorem tilted (inj : Function.Injective G) {c : Cell (Sym2 V)} (_hu : c.1 ⊆ links V)
    (fixed : ∀ i ∈ F, InCell (G i) c) (S : Finset V) (t q M x y : ℕ)
    (hp : 0 < x) (low : 5*x ≤ 4*y)
    (room : (internal c.1 S).card ≤ 2*(q-c.1.card)+2) (hq : c.1.card ≤ q)
    (far : ∀ i ∈ F, 4*t ≤ (internal (G i).edgeFinset S).card)
    (cap : ∀ i ∈ F, (G i).edgeFinset.card ≤ M) :
    2^t * F.card * (x^M*y^q) ≤ 4 * ((x+y)^q * y^M) := by
  let R := internal c.1 S
  let B := c.1 \ R
  let f := fun i => (R ∩ (G i).edgeFinset, B ∩ (G i).edgeFinset)
  have hinj : Set.InjOn f ↑F := by
    intro i hi j hj h
    obtain ⟨a, b⟩ := Prod.mk.inj h
    apply inj
    apply agree_cell (fixed i hi) (fixed j hj)
    intro e he
    by_cases hr : e ∈ R
    · simpa [hr] using Finset.ext_iff.mp a e
    · have hb : e ∈ B := mem_sdiff.mpr ⟨he, hr⟩
      simpa [hb] using Finset.ext_iff.mp b e
  have hmaps (i : I) (_ : i ∈ F) : f i ∈ R.powerset ×ˢ B.powerset :=
    mem_product.mpr ⟨mem_powerset.mpr inter_subset_left, mem_powerset.mpr inter_subset_left⟩
  have hab : R.card + B.card = c.1.card := by
    rw [add_comm]
    exact card_sdiff_add_card_eq_card (internal_subset _ _)
  have hcount (i : I) (hi : i ∈ F) :
      (internal (G i).edgeFinset S).card + (f i).2.card ≤ M := by
    have hd : Disjoint (internal (G i).edgeFinset S) (f i).2 := by
      apply Finset.disjoint_left.mpr
      intro e he he'
      obtain ⟨hc, hn⟩ := mem_sdiff.mp (mem_inter.mp he').1
      exact hn (Tilt.transfer he hc)
    rw [← card_union_of_disjoint hd]
    exact (card_le_card (union_subset (internal_subset _ _) inter_subset_right)).trans (cap i hi)
  apply Tilt.tally hinj hmaps hp low (by rwa [hab]) (by rwa [hab])
  · exact fun i hi => (Nat.add_le_add_right (far i hi) _).trans (hcount i hi)
  intro i hi
  apply le_trans _ (hcount i hi)
  apply Nat.add_le_add_right
  apply card_le_card
  intro e he
  obtain ⟨hr, hg⟩ := mem_inter.mp he
  exact Tilt.transfer hr hg

end
end DeckOne
