import DeckOne.Structure
import Mathlib.Data.Fintype.Option

/-! The saving obtained by recording an entire rooted chart. -/
namespace DeckOne
open SimpleGraph Finset
open scoped Classical
noncomputable section

namespace Disclosure
variable {V I J : Type}

open Chart in
lemma record (G : I → SimpleGraph V) (C : J → RootCard)
    (fit : ∀ i x, ∃ j, Fits (G i) x (C j)) (x : I → V) :
    ∃ f : I → J × (V → Option V), ∀ i l, f i = f l →
      ∀ e : Sym2 V, (∀ y ∈ e, (G i).Adj (x i) y) →
        (e ∈ (G i).edgeSet ↔ e ∈ (G l).edgeSet) := by
  choose card hcard using fun i => fit i (x i)
  have hu (i : I) : used G C (card i) := ⟨i, x i, hcard i⟩
  unfold Fits at hcard
  choose φ _ using hcard
  let pos (i : I) (y : V) : Option V :=
    if hy : y ∈ ballOne (G i) (x i) then
      some (number G C _ (hu i) (φ i ⟨y,hy⟩)) else none
  refine ⟨fun i => (card i,pos i), ?_⟩
  intro i l he e
  obtain ⟨hj,hp⟩ := Prod.mk.inj he
  induction e using Sym2.ind with
  | _ y z =>
    intro h
    have same (w : V) (hw : w ∈ s(y,z)) :
        ∃ (ha : w ∈ ballOne (G i) (x i)) (hb : w ∈ ballOne (G l) (x l)),
          number G C _ (hu i) (φ i ⟨w,ha⟩) = number G C _ (hu l) (φ l ⟨w,hb⟩) := by
      have ha : w ∈ ballOne (G i) (x i) := Or.inr (h w hw)
      have eq := congrFun hp w
      by_cases hb : w ∈ ballOne (G l) (x l)
      · exact ⟨ha,hb, by simpa [pos,ha,hb] using eq⟩
      simp [pos,ha,hb] at eq
    obtain ⟨_,_,hy⟩ := same y (Sym2.mem_mk_left ..)
    obtain ⟨_,_,hz⟩ := same z (Sym2.mem_mk_right ..)
    have hr := Chart.compare G C (hu i) (hu l) _ _ _ _ hj hy hz
    rw [SimpleGraph.Iso.map_adj_iff, SimpleGraph.Iso.map_adj_iff] at hr
    exact hr

lemma residual [Fintype V] (G : I → SimpleGraph V) (inj : Function.Injective G)
    (c : Cell (Sym2 V)) (S : Finset I) (fixed : ∀ i, InCell (G i) c)
    (hu : c.1 ⊆ links V) (D : Finset (Sym2 V)) (sub : D ⊆ c.1)
    (common : ∀ i ∈ S, ∀ j ∈ S, ∀ e ∈ D, e ∈ links V → (e ∈ (G i).edgeSet ↔ e ∈ (G j).edgeSet)) :
    S.card ≤ 2^(c.1.card - D.card) := by
  rw [← card_sdiff_of_subset sub, ← card_powerset]
  let send (i : I) := (c.1 \ D).filter (fun e => e ∈ (G i).edgeSet)
  apply card_le_card_of_injOn send
  · exact fun i _ => mem_powerset.mpr (filter_subset _ _)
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

theorem disclose {V I J : Type} [Fintype V] [Fintype J] [Fintype I]
    (G : I → SimpleGraph V) (C : J → RootCard)
    (size : Fintype.card J ≤ Fintype.card V)
    (fit : ∀ i x, ∃ j, Fits (G i) x (C j))
    (inj : Function.Injective G) (c : Cell (Sym2 V)) (hu : c.1 ⊆ links V)
    (t : ℕ) (F : Finset I) (fixed : ∀ i ∈ F, InCell (G i) c)
    (heavy : ∀ i ∈ F, ∃ x : V, t ≤ (c.1.filter fun e => ∀ y ∈ e, (G i).Adj x y).card) :
    2^t * F.card ≤ (Fintype.card V * (Fintype.card V+1)^Fintype.card V) * 2^c.1.card := by
  obtain hF | hF := F.eq_empty_or_nonempty
  · simp [hF]
  let H (i : F) := G i.val
  choose x hx using fun i : F => heavy i.val i.property
  let D (i : F) := c.1.filter fun e => ∀ y ∈ e, (H i).Adj (x i) y
  have sub (i : F) : D i ⊆ c.1 := filter_subset _ _
  obtain ⟨f,hf⟩ := Disclosure.record H C (fun i => fit i.val) x
  have bound (p : J × (V → Option V)) :
      (univ.filter fun i => f i = p).card ≤ 2^(c.1.card - t) := by
    let S := univ.filter fun i => f i = p
    obtain hs | ⟨a,ha⟩ := S.eq_empty_or_nonempty
    · change S.card ≤ _
      simp [hs]
    have same (i : F) (hi : i ∈ S) (e : Sym2 V) (he : e ∈ D a) :=
      hf a i ((mem_filter.mp ha).2.trans (mem_filter.mp hi).2.symm) e (mem_filter.mp he).2
    have h := Disclosure.residual H (inj.comp Subtype.val_injective) c S
      (fun i => fixed i.val i.property) hu (D a) (sub a)
      (fun i hi j hj e he _ => (same i hi e he).symm.trans (same j hj e he))
    exact h.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left (hx a) _))
  have h := card_le_mul_card_image_of_maps_to (s := univ) (t := univ) (f := f)
    (fun _ _ => mem_univ _) _ (fun p _ => bound p)
  rw [card_univ,Fintype.card_coe,card_univ,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_option] at h
  obtain ⟨a,ha⟩ := hF
  have ht : t ≤ c.1.card := (hx ⟨a,ha⟩).trans (card_le_card (sub _))
  apply (Nat.mul_le_mul_left (2^t) h).trans
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le ht, mul_comm]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ size)

end
end DeckOne
