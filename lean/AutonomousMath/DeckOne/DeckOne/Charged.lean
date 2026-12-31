import DeckOne.Disclose
import DeckOne.BoxWeight

/-! Charging a full chart against the weighted count under a global edge cap. -/
namespace DeckOne
open SimpleGraph Finset
open scoped Classical
noncomputable section

namespace Disclosure
variable {V I : Type}

lemma saving {q M t x y : ℕ} (hp : 0 < x) (hy : x ≤ y) (close : y ≤ 2*x) (ht : 2*t ≤ q) :
    2^t * choices (q-2*t) M * (x^M*y^q) ≤ (x+y)^q * y^M := by
  have sq : 2*y^2 < (x+y)^2 := by nlinarith [Nat.mul_le_mul_right y close]
  have hs : 2^t * y^(2*t) ≤ (x+y)^(2*t) := by
    rw [pow_mul, pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left sq.le t
  have split (a : ℕ) : a^q = a^(2*t)*a^(q-2*t) := by
    rw [← pow_add, Nat.add_sub_of_le ht]
  calc
    _ = (2^t * y^(2*t)) * (choices (q-2*t) M * (x^M*y^(q-2*t))) := by
      rw [split y]; ac_rfl
    _ ≤ (x+y)^(2*t) * ((x+y)^(q-2*t) * y^M) := Nat.mul_le_mul hs (Box.weighted hy)
    _ = _ := by rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le ht]

lemma capped [Fintype V] (G : I → SimpleGraph V) (inj : Function.Injective G)
    (c : Cell (Sym2 V)) (S : Finset I) (fixed : ∀ i, InCell (G i) c)
    (hu : c.1 ⊆ links V) (D : Finset (Sym2 V)) (sub : D ⊆ c.1)
    (M : ℕ) (cap : ∀ i, (G i).edgeFinset.card ≤ M)
    (common : ∀ i ∈ S, ∀ j ∈ S, ∀ e ∈ D, e ∈ links V → (e ∈ (G i).edgeSet ↔ e ∈ (G j).edgeSet)) :
    S.card ≤ choices (c.1.card - D.card) M := by
  rw [← card_sdiff_of_subset sub]
  refine le_trans (b := ((range (M+1)).biUnion fun j => powersetCard j (c.1 \ D)).card) ?_ ?_
  swap
  · unfold choices
    apply card_biUnion_le.trans
    exact sum_le_sum fun j _ => (card_powersetCard ..).le
  let send (i : I) := (c.1 \ D).filter (fun e => e ∈ (G i).edgeSet)
  apply card_le_card_of_injOn send
  · intro i _
    have cnt : (send i).card ≤ M := by
      apply le_trans _ (cap i)
      exact card_le_card fun e he => mem_edgeFinset.mpr (mem_filter.mp he).2
    exact mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le cnt),
      mem_powersetCard.mpr ⟨filter_subset _ _,rfl⟩⟩
  intro i hi j hj eq
  apply inj
  apply edgeSet_injective
  ext e
  by_cases hd : e ∈ D
  · exact common i hi j hj e hd (hu (sub hd))
  by_cases hu : e ∈ c.1
  · have h := Iff.of_eq (congrArg (fun A => e ∈ A) eq)
    simpa [send,hu,hd] using h
  by_cases diag : e.IsDiag
  · exact iff_of_false (fun p => (G i).not_isDiag_of_mem_edgeSet p diag)
      (fun p => (G j).not_isDiag_of_mem_edgeSet p diag)
  have he : e ∈ links V := mem_filter.mpr ⟨mem_univ _,diag⟩
  exact (fixed i e he hu).trans (fixed j e he hu).symm

end Disclosure

theorem charged {V I J : Type} [Fintype V] [Fintype J] [Fintype I]
    (G : I → SimpleGraph V) (C : J → RootCard)
    (size : Fintype.card J ≤ Fintype.card V)
    (fit : ∀ i x, ∃ j, Fits (G i) x (C j))
    (inj : Function.Injective G) (c : Cell (Sym2 V)) (hu : c.1 ⊆ links V)
    (t q M x y : ℕ) (hp : 0 < x) (hy : x ≤ y) (close : y ≤ 2*x) (hq : c.1.card ≤ q)
    (F : Finset I) (fixed : ∀ i ∈ F, InCell (G i) c)
    (heavy : ∀ i ∈ F, ∃ z : V, 2*t ≤ (c.1.filter fun e => ∀ y ∈ e, (G i).Adj z y).card)
    (cap : ∀ i ∈ F, (G i).edgeFinset.card ≤ M) :
    2^t * F.card * (x^M*y^q) ≤ (Fintype.card V * (Fintype.card V+1)^Fintype.card V) * ((x+y)^q * y^M) := by
  obtain hF | hF := F.eq_empty_or_nonempty
  · simp [hF]
  let H (i : F) := G i.val
  choose z hx using fun i : F => heavy i.val i.property
  let D (i : F) := c.1.filter fun e => ∀ y ∈ e, (H i).Adj (z i) y
  have sub (i : F) : D i ⊆ c.1 := filter_subset _ _
  obtain ⟨f,hf⟩ := Disclosure.record H C (fun i => fit i.val) z
  have bound (p : J × (V → Option V)) :
      (univ.filter fun i => f i = p).card ≤ choices (q-2*t) M := by
    let S := univ.filter fun i => f i = p
    obtain hs | ⟨a,ha⟩ := S.eq_empty_or_nonempty
    · change S.card ≤ _
      simp [hs]
    have same (i : F) (hi : i ∈ S) (e : Sym2 V) (he : e ∈ D a) :=
      hf a i ((mem_filter.mp ha).2.trans (mem_filter.mp hi).2.symm) e (mem_filter.mp he).2
    have h := Disclosure.capped H (inj.comp Subtype.val_injective) c S
      (fun i => fixed i.val i.property) hu (D a) (sub a) M (fun i => cap i.val i.property)
      (fun i hi j hj e he _ => (same i hi e he).symm.trans (same j hj e he))
    exact h.trans (Box.choices_mono ((Nat.sub_le_sub_left (hx a) _).trans (Nat.sub_le_sub_right hq _)) le_rfl)
  have h := card_le_mul_card_image_of_maps_to (s := univ) (t := univ) (f := f)
    (fun _ _ => mem_univ _) _ (fun p _ => bound p)
  rw [card_univ,Fintype.card_coe,card_univ,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_option] at h
  obtain ⟨a,ha⟩ := hF
  have ht : 2*t ≤ q := (hx ⟨a,ha⟩).trans ((card_le_card (sub _)).trans hq)
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (2^t) h)).trans
  apply le_trans _ (Nat.mul_le_mul (Nat.mul_le_mul_right ((Fintype.card V+1)^Fintype.card V) size)
    (Disclosure.saving (M := M) hp hy close ht))
  exact le_of_eq (by ac_rfl)

end
end DeckOne
