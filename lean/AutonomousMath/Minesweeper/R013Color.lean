import R013Board
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace Sevens
open Finset
set_option maxHeartbeats 1000000

def prev (x : Int) := x-1
def strip (X : Finset Int) := X ∪ X.image prev

theorem strip_low {X : Finset Int} (hne : X.Nonempty) :
    X.card+1 ≤ (strip X).card := by
  obtain ⟨a,ha,hmin⟩ := X.exists_min_image id hne
  have hn : a-1 ∉ X := by
    intro h
    have := hmin _ h
    simp only [id] at this
    omega
  rw [← card_insert_of_notMem hn]
  apply card_le_card
  intro i hi
  rcases mem_insert.mp hi with rfl|hi
  · exact mem_union.mpr (Or.inr (mem_image.mpr ⟨a,ha,rfl⟩))
  · exact mem_union.mpr (Or.inl hi)

def phase (t x : Int) : Int := if (x-t)%3 = 0 then 1 else 0
def tint (t x : Int) := phase t x - phase t (x-1)

theorem period_three (t x : Int) : tint t x + tint t (x+1) + tint t (x+2) = 0 := by
  have h : phase t (x+2) = phase t (x-1) := by
    unfold phase
    have h' : (x+2-t)%3 = (x-1-t)%3 := by omega
    rw [h']
  unfold tint
  rw [show x+1-1 = x by omega,show x+2-1 = x+1 by omega,h]
  omega

theorem pred_injective : Function.Injective prev := by
  intro x y he
  unfold prev at he
  omega

theorem strip_delta {X : Finset Int} {a b : Int}
    (he : insert (a-1) X = insert b (X.image prev))
    (ha : a-1 ∉ X) (hb : b ∉ X.image prev) (f : Int → Int) :
    (∑ x ∈ X, (f x - f (x-1))) = f b - f (a-1) := by
  have e := congrArg (fun S : Finset Int => ∑ x ∈ S, f x) he
  rw [sum_insert ha, sum_insert hb, sum_image pred_injective.injOn] at e
  unfold prev at e
  rw [sum_sub_distrib]
  omega

theorem axis_color {X : Finset Int} {x : Int} {h : Nat}
    (hh : h%3 = 1) (hx : x ∈ X) (hx' : x+1 ∈ X)
    (hcard : X.card = h) (hstrip : (strip X).card = h+1) :
    ∃ t : Int, (∑ i ∈ X, tint t i) ≠ 0 ∧
    ((x-1 ∉ X ∨ x+2 ∉ X) → tint t x + tint t (x+1) = 0) := by
  have hxne : X.Nonempty := ⟨x,hx⟩
  obtain ⟨a,ha,hmin⟩ := X.exists_min_image id hxne
  obtain ⟨b,hb,hmax⟩ := X.exists_max_image id hxne
  simp only [id] at hmin hmax
  have han : a-1 ∉ X := by intro hu; have := hmin _ hu; omega
  have hbn : b ∉ X.image prev := by
    intro he
    obtain ⟨v,hv,he⟩ := mem_image.mp he
    unfold prev at he
    have := hmax v hv
    omega
  have e₁ : insert (a-1) X = strip X := by
    apply eq_of_subset_of_card_le
    · intro v hv
      rcases mem_insert.mp hv with rfl|h
      · exact mem_union.mpr (Or.inr (mem_image.mpr ⟨a,ha,rfl⟩))
      · exact mem_union.mpr (Or.inl h)
    · rw [card_insert_of_notMem han, hcard, hstrip]
  have e₂ : insert b (X.image prev) = strip X := by
    apply eq_of_subset_of_card_le
    · intro v hv
      rcases mem_insert.mp hv with rfl|h
      · exact mem_union.mpr (Or.inl hb)
      · exact mem_union.mpr (Or.inr h)
    · rw [card_insert_of_notMem hbn,card_image_of_injective _ pred_injective,hcard,hstrip]
  have D := strip_delta (e₁.trans e₂.symm) han hbn
  have width := D id
  simp only [id,show ∀ i : Int, i-(i-1) = 1 by intro i; omega] at width
  simp [hcard] at width
  have left : x-1 ∉ X → x = a := by
    intro hn
    have hm : x-1 ∈ strip X := mem_union.mpr (Or.inr (mem_image.mpr ⟨x,hx,rfl⟩))
    rw [← e₁] at hm
    rcases mem_insert.mp hm with h|h
    · omega
    · contradiction
  have right : x+2 ∉ X → x+1 = b := by
    intro hn
    have hm : x+1 ∈ strip X := mem_union.mpr (Or.inl hx')
    rw [← e₂] at hm
    rcases mem_insert.mp hm with h|h
    · exact h
    obtain ⟨v,hv,he⟩ := mem_image.mp h
    unfold prev at he
    exact False.elim (hn (by rw [show x+2 = v by omega]; exact hv))
  by_cases hl : x-1 ∉ X
  · refine ⟨a,?_,?_⟩
    · unfold tint
      rw [D]
      unfold phase
      rw [ite_eq_left (by omega), ite_eq_right (by omega)]
      decide
    · intro _
      have := left hl
      unfold tint phase
      split_ifs <;> omega
  · refine ⟨a-1,?_,?_⟩
    · unfold tint
      rw [D]
      unfold phase
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      decide
    · intro h
      have := right (h.resolve_left hl)
      unfold tint phase
      split_ifs <;> omega

def ink (s t : Int) (p : Point) := tint s p.1 * tint t p.2

theorem ink_product (s t : Int) (X Y : Finset Int) :
    (∑ v ∈ X ×ˢ Y, ink s t v) = (∑ i ∈ X, tint s i) * ∑ j ∈ Y, tint t j := by
  rw [sum_product,sum_mul]
  simp only [ink,mul_sum]

def two (a : Int) : Finset Int := {a,a+1}
def three (a : Int) : Finset Int := {a,a+1,a+2}

theorem sum_two (s a : Int) : (∑ x ∈ two a,tint s x) = tint s a + tint s (a+1) := by
  simp [two]

theorem sum_three (s a : Int) : (∑ x ∈ three a,tint s x) = 0 := by
  simp [three,← add_assoc,period_three]

theorem quad_prod (u : Point) : quad u = two u.1 ×ˢ two u.2 := by
  ext p
  simp [in_quad,two]
  omega

theorem right_pair (s t : Int) (x y : Int) :
    (∑ p ∈ quad (x,y) ∪ quad (x+1,y), ink s t p) = 0 := by
  have he : quad (x,y) ∪ quad (x+1,y) = three x ×ˢ two y := by
    ext p
    simp [in_quad,two,three]
    omega
  rw [he, ink_product, sum_three, zero_mul]

theorem lower_pair (s t : Int) (x y : Int) :
    (∑ p ∈ quad (x,y) ∪ quad (x,y+1), ink s t p) = 0 := by
  have he : quad (x,y) ∪ quad (x,y+1) = two x ×ˢ three y := by
    ext p
    simp [in_quad,two,three]
    omega
  rw [he, ink_product, sum_three, mul_zero]

theorem paired_zero {u v : Point} (hne : u ≠ v) (hv : near u v)
    (hs : (quad u ∪ quad v).card ≤ 6) (s t : Int) :
    (∑ p ∈ quad u ∪ quad v, ink s t p) = 0 := by
  have eq : u.1 = v.1 ∨ u.2 = v.2 := by
    by_contra h
    have sub : quad u ∩ quad v ⊆ {(max u.1 v.1,max u.2 v.2)} := by
      intro p hp
      rw [mem_singleton]
      simp only [mem_inter,in_quad] at hp
      apply Prod.ext <;> simp only <;> omega
    have hh := card_le_card sub
    rw [card_singleton] at hh
    have he := card_union_add_card_inter (quad u) (quad v)
    rw [quad_four,quad_four] at he
    omega
  rcases u with ⟨x,y⟩
  rcases v with ⟨a,b⟩
  simp only [near] at hv
  simp only at eq
  have hne' : x ≠ a ∨ y ≠ b := by grind
  have hdir : (x = a ∧ b = y+1) ∨ (x = a ∧ y = b+1) ∨ (y = b ∧ a = x+1) ∨ (y = b ∧ x = a+1) := by omega
  rcases hdir with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact lower_pair s t _ _
  · rw [union_comm]
    exact lower_pair s t _ _
  · exact right_pair s t _ _
  · rw [union_comm]
    exact right_pair s t _ _

theorem block_lower {M V : Finset Point} (hg : ∀ v ∈ V, Good M v) :
    3*V.card ≤ (blocks V).card := by
  obtain ⟨s,E,_,_,ha,_⟩ := decompose M V hg
  omega

theorem missing_pair {M V : Finset Point} {u b : Point}
    (hg : ∀ v ∈ V, Good M v) (hu : u ∈ V)
    (hb : b ∉ V) (hub : near u b) (hbM : b ∉ M) :
    Disjoint (quad u) (blocks (V.erase u)) := by
  obtain ⟨_,w,_,_,hw⟩ := hg u hu
  have he := hw b hub (by intro e; subst b; contradiction) hbM
  apply sep
  intro v hv hn
  obtain ⟨hne,hv⟩ := mem_erase.mp hv
  have h := hw v hn hne (hg v hv).1
  exact hb (by rw [he,← h]; exact hv)

theorem isolated_size {M V : Finset Point} {u b : Point}
    (hg : ∀ v ∈ V, Good M v) (hu : u ∈ V)
    (hb : b ∉ V) (hub : near u b) (hbM : b ∉ M) :
    (blocks V).card = 4 + (blocks (V.erase u)).card := by
  have hd := missing_pair hg hu hb hub hbM
  rw [← quad_four u, ← card_union_of_disjoint hd]
  unfold blocks
  rw [← biUnion_insert, insert_erase hu]

theorem tight_blank {M V : Finset Point}
    (hg : ∀ v ∈ V, Good M v) (ht : (blocks V).card ≤ 3*V.card)
    {u b : Point} (hu : u ∈ V) (hub : near u b) (hbM : b ∉ M) : b ∈ V := by
  by_contra hb
  have he := isolated_size hg hu hb hub hbM
  have ha := block_lower (M:=M) (V:=V.erase u)
    (fun v hv => hg v (mem_erase.mp hv).2)
  have := card_erase_add_one hu
  omega

theorem tight_color {M V : Finset Point} (hg : ∀ v ∈ V, Good M v)
    (htight : (blocks V).card ≤ 3*V.card) (s t : Int) :
    (∑ p ∈ blocks V, ink s t p) = 0 := by
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    by_cases h : V.Nonempty
    · obtain ⟨u,hu⟩ := h
      obtain ⟨huM,b,hbu,hub,un⟩ := hg u hu
      let T := V.erase u
      have hT : T ⊂ V := erase_ssubset hu
      have ht : V = insert u T := (insert_erase hu).symm
      have ct : V.card = T.card+1 := by unfold T; have := card_erase_add_one hu; omega
      by_cases hb : b ∈ V
      · let R := T.erase b
        have hbt : b ∈ T := mem_erase.mpr ⟨hbu,hb⟩
        have hR : R ⊂ T := erase_ssubset hbt
        have hrv : R ⊂ V := ssubset_trans hR hT
        have hr : T = insert b R := (insert_erase hbt).symm
        have cr : T.card = R.card+1 := (card_erase_add_one hbt).symm
        obtain ⟨hbM,z,_,_,bn⟩ := hg b hb
        have hzu : u = z := bn u (by unfold near at *; omega) (Ne.symm hbu) huM
        subst z
        have hd : Disjoint (quad u ∪ quad b) (blocks R) := by
          apply disjoint_union_left.mpr
          constructor
          · apply sep
            intro v hv hn
            obtain ⟨hvb,hvt⟩ := mem_erase.mp hv
            exact hvb (un v hn (mem_erase.mp hvt).1 (hg v (hrv.1 hv)).1)
          · apply sep
            intro v hv hn
            obtain ⟨hvb,hvt⟩ := mem_erase.mp hv
            exact (mem_erase.mp hvt).1 (bn v hn hvb (hg v (hrv.1 hv)).1)
        have hblock : blocks V = (quad u ∪ quad b) ∪ blocks R := by
          rw [ht,hr]
          simp only [blocks,biUnion_insert,union_assoc]
        have hgr : ∀ v ∈ R, Good M v := fun v hv => hg v (hrv.1 hv)
        have ha := block_lower hgr
        have hc := pair_six (Ne.symm hbu)
        rw [hblock,card_union_of_disjoint hd] at htight
        have hh := ih R hrv hgr (by omega)
        have hw := paired_zero (Ne.symm hbu) hub (by omega) s t
        rw [hblock,sum_union hd,hw,hh,add_zero]
      · have hd : Disjoint (quad u) (blocks T) := by
          apply sep
          intro v hv hn
          have hve := un v hn (mem_erase.mp hv).1 (hg v (hT.1 hv)).1
          subst v
          exact hb (hT.1 hv)
        have hblock : blocks V = quad u ∪ blocks T := by rw [ht]; simp [blocks]
        rw [hblock,card_union_of_disjoint hd,quad_four] at htight
        have ha := block_lower (M:=M) (V:=T) (fun v hv => hg v (hT.1 hv))
        omega
    · rw [not_nonempty_iff_eq_empty.mp h]
      simp [blocks]

end Sevens
