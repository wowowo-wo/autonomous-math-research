import DeckOne.BuildCode
import DeckOne.BuildStar

namespace DeckOne
open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Build

variable {m k r : ℕ}

def classes (r : ℕ) (S : Finset (Board m)) : Setoid S where
  r B C := Nonempty (graph r B.val ≃g graph r C.val)
  iseqv := by
    constructor
    · intro B
      exact ⟨Iso.refl⟩
    · rintro B C ⟨f⟩
      exact ⟨f.symm⟩
    rintro B C D ⟨f⟩ ⟨g⟩
    exact ⟨RelIso.trans f g⟩

/-- Choose a single representative of each isomorphism type in a subfamily. -/
lemma representatives (hm : 0 < m) (hr : r ≤ 1)
    (S : Finset (Board m)) (hs : S ⊆ balanced m k) :
    ∃ (K : ℕ) (p : Fin K → S),
      (∀ i j, Nonempty (graph r (p i).val ≃g graph r (p j).val) → i = j) ∧
      S.card ≤ K * Fintype.card (Code m r k) := by
  let _ := classes r S
  let Q := Quotient (classes r S)
  let _ : Fintype Q := Fintype.ofFinite Q
  let target (q : Q) := graph r q.out.val
  have ht (q : Q) (x : Vert m r) : (target q).degree x ≤ k + 2 :=
    degree r (hs q.out.property) x
  let proj (B : S) : Q := Quotient.mk (classes r S) B
  have H (B : S) : Nonempty (graph r B.val ≃g target (proj B)) := by
    apply Quotient.exact (s := classes r S)
    exact (proj B).out_eq.symm
  let f (B : S) := (H B).some
  let send (B : S) : Q × Code m r k := (proj B, code hm (ht (proj B)) (f B))
  have hinj : Function.Injective send := by
    intro B C he
    have e : proj B = proj C := congrArg Prod.fst he
    have u : code hm (ht (proj B)) (f B) = code hm (ht (proj C)) (f C) :=
      congrArg Prod.snd he
    have aux (q t : Q) (a : graph r B.val ≃g target q) (b : graph r C.val ≃g target t)
        (eq : q = t) (hh : code hm (ht q) a = code hm (ht t) b) : B = C := by
      subst t
      exact Subtype.ext (code_inj hm (ht q) hr a b hh)
    exact aux _ _ (f B) (f C) e u
  let e := (Fintype.equivFin Q).symm
  refine ⟨Fintype.card Q, fun i => (e i).out, ?_, ?_⟩
  · intro i j h
    apply e.injective
    have hh : proj (e i).out = proj (e j).out := Quotient.sound (s := classes r S) h
    exact (e i).out_eq.symm.trans (hh.trans (e j).out_eq)
  simpa only [Fintype.card_coe, Fintype.card_prod Q] using Fintype.card_le_of_injective send hinj

/-- Pigeonhole the ordered degrees. The resulting graphs have identical
rooted cards at corresponding vertices, even before forgetting vertex names. -/
lemma common_deck (m k r : ℕ) :
    ∃ (S : Finset (Board m)) (cards : Vert m r → RootCard), S ⊆ balanced m k ∧
      (∀ B ∈ S, ∀ x, Fits (graph r B) x (cards x)) ∧
      (balanced m k).card ≤ S.card * (k+3)^(2*m+r) := by
  let D := Vert m r → Fin (k+3)
  let profile (B : Board m) : D := fun x =>
    if h : B ∈ balanced m k then ⟨(graph r B).degree x, Nat.lt_succ_of_le (degree r h x)⟩
    else 0
  let fiber (p : D) := (balanced m k).filter (fun B => profile B = p)
  obtain ⟨p,_,hp⟩ := exists_max_image (univ : Finset D) (fun p => (fiber p).card)
    univ_nonempty
  refine ⟨fiber p, fun x => star (p x).val, filter_subset _ _, ?_, ?_⟩
  · intro B hB x
    obtain ⟨hb,he⟩ := mem_filter.mp hB
    rw [← he]
    simp only [profile, dite_eq_left hb]
    exact fits_star B x
  have h := card_le_mul_card_image_of_maps_to (s := balanced m k) (t := univ)
    (f := profile) (fun _ _ => mem_univ _) _ hp
  simpa only [card_univ, D, Fintype.card_fun, Fintype.card_fin, card_vert] using h

end Build
open Build

/-- Lower count from balanced boards. With r = 0 or 1, the two parts have
sizes m and m+r and the same spanning path works in every graph. -/
theorem buildLower (m k r : ℕ) (hm : 0 < m) (hr : r ≤ 1) :
    ∃ (K : ℕ) (G : Fin K → SimpleGraph (Build.Vert m r)) (cards : Build.Vert m r → RootCard),
      (∀ i, (G i).Connected) ∧ (∀ i x, (G i).degree x ≤ k + 2) ∧
      (∀ i x, Fits (G i) x (cards x)) ∧ (∀ i j, Nonempty (G i ≃g G j) → i = j) ∧
      (balanced m k).card ≤ K * 2^(2*m) * (k+3)^(2*m+r) * (2*m+r) * (k+2)^(2*m+r) := by
  obtain ⟨S,cards,hs,hfit,hsize⟩ := common_deck m k r
  obtain ⟨K,p,hiso,hcount⟩ := representatives hm hr S hs
  refine ⟨K, fun i => graph r (p i).val, cards, fun i => connected hm hr _,
    fun i => Build.degree r (hs (p i).property), fun i => hfit _ (p i).property, hiso, ?_⟩
  rw [card_code] at hcount
  apply hsize.trans
  apply (Nat.mul_le_mul_right _ hcount).trans
  exact le_of_eq (by ac_rfl)

end
end DeckOne
