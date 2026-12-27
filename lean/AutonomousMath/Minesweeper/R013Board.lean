import R013Sevens
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Card

namespace Sevens
open Finset
set_option maxHeartbeats 1200000

def near (v w : Point) : Prop :=
  v.1-1 ≤ w.1 ∧ w.1 ≤ v.1+1 ∧ v.2-1 ≤ w.2 ∧ w.2 ≤ v.2+1

def Good (M : Finset Point) (v : Point) : Prop :=
  v ∉ M ∧ ∃ b, b ≠ v ∧ near v b ∧ ∀ w, near v w → w ≠ v → w ∉ M → w = b

def quad (v : Point) : Finset Point :=
  {v,(v.1+1,v.2),(v.1,v.2+1),(v.1+1,v.2+1)}

theorem in_quad {v p : Point} : p ∈ quad v ↔
    v.1 ≤ p.1 ∧ p.1 ≤ v.1+1 ∧ v.2 ≤ p.2 ∧ p.2 ≤ v.2+1 := by
  rcases v with ⟨x,y⟩
  rcases p with ⟨a,b⟩
  simp [quad, Prod.mk.injEq]
  omega

theorem quad_four (v : Point) : (quad v).card = 4 := by
  rcases v with ⟨x,y⟩
  simp [quad, card_insert_of_notMem]


theorem filter_partition (xs : List Point) (p : Point → Bool) :
    (xs.filter p).length + (xs.filter (fun x => !(p x))).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a l ih =>
    cases h : p a <;> simp [h] <;> omega

theorem good_of_seven (M : List Point) (v : Point) (hv : seven M v = true) :
    Good M.toFinset v := by
  simp [seven] at hv
  refine ⟨by simpa using hv.1, ?_⟩
  have hp := filter_partition (neighbors v) M.contains
  have hlen : (neighbors v).length = 8 := rfl
  have he : ((neighbors v).filter (fun x => !(M.contains x))).length = 1 := by
    have := hv.2
    omega
  obtain ⟨b,hb⟩ := List.length_eq_one_iff.mp he
  have hbs : b ∈ neighbors v := by
    have hx : b ∈ (neighbors v).filter (fun x => !(M.contains x)) := by rw [hb]; simp
    exact (List.mem_filter.mp hx).1
  refine ⟨b,?_,?_,?_⟩
  · intro h
    subst b
    rcases v with ⟨x,y⟩
    simp [neighbors] at hbs
    omega
  · rcases v with ⟨x,y⟩
    rcases b with ⟨a,c⟩
    simp [neighbors,near] at hbs ⊢
    omega
  · intro w hw hne hnot
    have hn : w ∈ neighbors v := by
      rcases v with ⟨x,y⟩
      rcases w with ⟨a,b⟩
      simp [near,neighbors] at hw hne ⊢
      omega
    have hx : w ∈ (neighbors v).filter (fun x => !(M.contains x)) := by
      simp at hnot
      simp [hn,hnot]
    rw [hb] at hx
    simpa using hx

theorem pair_six {u v : Point} (hne : u ≠ v) : 6 ≤ (quad u ∪ quad v).card := by
  suffices ∃ a b : Point, a ≠ b ∧ a ∈ quad v ∧ b ∈ quad v ∧ a ∉ quad u ∧ b ∉ quad u by
    obtain ⟨a,b,hab,ha,hb,ha',hb'⟩ := this
    have sub : insert a (insert b (quad u)) ⊆ quad u ∪ quad v := by
      intro x hx
      simp at hx ⊢
      rcases hx with rfl|rfl|h
      · exact Or.inr ha
      · exact Or.inr hb
      · exact Or.inl h
    have hs := card_le_card sub
    rw [card_insert_of_notMem (by simp [hab,ha']),card_insert_of_notMem hb',quad_four] at hs
    exact hs
  rcases u with ⟨x,y⟩
  rcases v with ⟨a,b⟩
  have hne' : x ≠ a ∨ y ≠ b := by grind
  by_cases h : a < x
  · exact ⟨(a,b),(a,b+1),by simp [in_quad]; omega⟩
  by_cases h' : x < a
  · exact ⟨(a+1,b),(a+1,b+1),by simp [in_quad]; omega⟩
  by_cases hy : b < y
  · exact ⟨(a,b),(a+1,b),by simp [in_quad]; omega⟩
  exact ⟨(a,b+1),(a+1,b+1),by simp [in_quad]; omega⟩

def blocks (V : Finset Point) := V.biUnion quad

theorem sep {u : Point} {V : Finset Point} (h : ∀ v ∈ V, ¬ near u v) :
    Disjoint (quad u) (blocks V) := by
  apply disjoint_left.mpr
  intro p hp hq
  obtain ⟨v,hv,hp'⟩ := mem_biUnion.mp hq
  apply h v hv
  simp only [in_quad] at hp hp'
  unfold near
  omega

theorem decompose (M V : Finset Point) (hg : ∀ v ∈ V, Good M v) :
    ∃ (s : Nat) (E : Finset Point), s%2 = V.card%2 ∧ E.card ≤ s ∧
      3*V.card+s ≤ (blocks V).card ∧
      ∀ v ∈ V, ∀ w, near v w → w ∉ M → w ∉ V → w ∈ E := by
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
        obtain ⟨s,E,hp,hc,ha,hw⟩ := ih R hrv (fun v hv => hg v (hrv.1 hv))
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
        refine ⟨s,E,by omega,hc,?_,?_⟩
        · have hblock : blocks V = (quad u ∪ quad b) ∪ blocks R := by
            rw [ht,hr]
            simp only [blocks,biUnion_insert,union_assoc]
          rw [hblock,card_union_of_disjoint hd]
          have hs := pair_six (Ne.symm hbu)
          omega
        · intro v hv w hn hm hnV
          have hwu : w ≠ u := by intro e; exact hnV (e.symm ▸ hu)
          have hwb : w ≠ b := by intro e; exact hnV (e.symm ▸ hb)
          by_cases e : v = u
          · subst v; exact False.elim (hwb (un w hn hwu hm))
          by_cases f : v = b
          · subst v; exact False.elim (hwu (bn w hn hwb hm))
          exact hw v (mem_erase.mpr ⟨f,mem_erase.mpr ⟨e,hv⟩⟩) w hn hm
            (fun h => hnV (hrv.1 h))
      · obtain ⟨s,E,hp,hc,ha,hw⟩ := ih T hT (fun v hv => hg v (hT.1 hv))
        refine ⟨s+1,insert b E,by omega,?_,?_,?_⟩
        · have := card_insert_le b E
          omega
        · have hd : Disjoint (quad u) (blocks T) := by
            apply sep
            intro v hv hn
            have hve := un v hn (mem_erase.mp hv).1 (hg v (hT.1 hv)).1
            subst v
            exact hb (hT.1 hv)
          have hblock : blocks V = quad u ∪ blocks T := by rw [ht]; simp [blocks]
          rw [hblock,card_union_of_disjoint hd,quad_four]
          omega
        · intro v hv w hn hm hnV
          by_cases e : v = u
          · subst v
            exact mem_insert.mpr (Or.inl (un w hn (by intro f; subst w; exact hnV hu) hm))
          exact mem_insert.mpr (Or.inr (hw v (mem_erase.mpr ⟨e,hv⟩) w hn hm
            (fun h => hnV (hT.1 h))))
    · rw [not_nonempty_iff_eq_empty.mp h]
      exact ⟨0,∅,by simp⟩

def grow (S : Finset Point) (step : Point → Point) := S ∪ S.image step

theorem grow_area (S : Finset Point) (step : Point → Point) (along across : Point → Int)
    (ha : ∀ v, along (step v) = along v - 1)
    (hb : ∀ v, across (step v) = across v) :
    S.card + (S.image across).card ≤ (grow S step).card := by
  let D := grow S step \ S
  have hsub : S.image across ⊆ D.image across := by
    intro j hj
    obtain ⟨v,hv,hj⟩ := mem_image.mp hj
    let F := S.filter (fun x => across x = j)
    have hF : F.Nonempty := ⟨v,mem_filter.mpr ⟨hv,hj⟩⟩
    obtain ⟨p,hp,hmin⟩ := F.exists_min_image along hF
    obtain ⟨hpS,hpj⟩ := mem_filter.mp hp
    refine mem_image.mpr ⟨step p, mem_sdiff.mpr ⟨?_,?_⟩, by rw [hb,hpj]⟩
    · exact mem_union.mpr (Or.inr (mem_image.mpr ⟨p,hpS,rfl⟩))
    · intro h
      have hx := hmin (step p) (mem_filter.mpr ⟨h,by rw [hb,hpj]⟩)
      rw [ha] at hx
      omega
  have h1 := card_le_card hsub
  have h2 : (D.image across).card ≤ D.card := card_image_le
  have h3 : D.card + S.card = (grow S step).card :=
    card_sdiff_add_card_eq_card (by intro x hx; exact mem_union.mpr (Or.inl hx))
  omega

theorem grow_span {S : Finset Point} (hne : S.Nonempty) (step : Point → Point)
    (along : Point → Int) (ha : ∀ v, along (step v) = along v - 1) :
    (S.image along).card + 1 ≤ ((grow S step).image along).card := by
  obtain ⟨v,hv,hmin⟩ := S.exists_min_image along hne
  have hnot : along (step v) ∉ S.image along := by
    intro h
    obtain ⟨p,hp,he⟩ := mem_image.mp h
    have := hmin p hp
    rw [ha] at he
    omega
  rw [← card_insert_of_notMem hnot]
  apply card_le_card
  intro i hi
  rcases mem_insert.mp hi with eq|hm
  · exact mem_image.mpr ⟨step v, mem_union.mpr
      (Or.inr (mem_image.mpr ⟨v,hv,rfl⟩)), eq.symm⟩
  · obtain ⟨p,hp,he⟩ := mem_image.mp hm
    exact mem_image.mpr ⟨p,mem_union.mpr (Or.inl hp),he⟩

def west (v : Point) : Point := (v.1-1,v.2)
def north (v : Point) : Point := (v.1,v.2-1)
def halo (S : Finset Point) := grow (grow S west) north

theorem halo_volume {S : Finset Point} (hne : S.Nonempty) :
    S.card + (S.image Prod.fst).card + (S.image Prod.snd).card + 1 ≤ (halo S).card := by
  have a := grow_area S west Prod.fst Prod.snd (fun _ => rfl) (fun _ => rfl)
  have b := grow_span hne west Prod.fst (fun _ => rfl)
  have c := grow_area (grow S west) north Prod.snd Prod.fst (fun _ => rfl) (fun _ => rfl)
  unfold halo
  omega

theorem box_volume (S : Finset Point) :
    S.card ≤ (S.image Prod.fst).card * (S.image Prod.snd).card := by
  rw [← card_product]
  apply card_le_card
  intro v hv
  exact mem_product.mpr ⟨mem_image.mpr ⟨v,hv,rfl⟩,mem_image.mpr ⟨v,hv,rfl⟩⟩

theorem halo_near {V : Finset Point} {w : Point} (hw : w ∈ halo (blocks V)) :
    ∃ v ∈ V, near v w := by
  obtain ⟨p,hp,hwp⟩ : ∃ p ∈ grow (blocks V) west, w = p ∨ w = north p := by
    rcases mem_union.mp hw with h|h
    · exact ⟨w,h,Or.inl rfl⟩
    obtain ⟨p,hp,he⟩ := mem_image.mp h
    exact ⟨p,hp,Or.inr he.symm⟩
  obtain ⟨q,hq,hpq⟩ : ∃ q ∈ blocks V, p = q ∨ p = west q := by
    rcases mem_union.mp hp with h|h
    · exact ⟨p,h,Or.inl rfl⟩
    obtain ⟨q,hq,he⟩ := mem_image.mp h
    exact ⟨q,hq,Or.inr he.symm⟩
  obtain ⟨v,hv,hqv⟩ := mem_biUnion.mp hq
  refine ⟨v,hv,?_⟩
  rw [in_quad] at hqv
  rcases hwp with rfl|rfl <;> rcases hpq with rfl|rfl <;>
    simp only [near,west,north] <;> omega

theorem volume_bound {M V : Finset Point} (hne : V.Nonempty)
    (hg : ∀ v ∈ V, Good M v) :
    2*V.card+1+side (area V.card) ≤ M.card := by
  obtain ⟨s,E,hpar,hE,hA,hW⟩ := decompose M V hg
  have hsub : halo (blocks V) ⊆ (M ∪ V) ∪ E := by
    intro w hw
    obtain ⟨v,hv,hnear⟩ := halo_near hw
    by_cases hm : w ∈ M
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl hm)))
    by_cases hv' : w ∈ V
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr hv')))
    exact mem_union.mpr (Or.inr (hW v hv w hnear hm hv'))
  have hcard := card_le_card hsub
  have hcard' := card_union_le (M ∪ V) E
  have hcard'' := card_union_le M V
  have hn : (blocks V).Nonempty := by
    obtain ⟨v,hv⟩ := hne
    exact ⟨v,mem_biUnion.mpr ⟨v,hv,by simp [quad]⟩⟩
  have he := halo_volume hn
  have hb := box_volume (blocks V)
  exact area_bound (d:=0) (n:=M.card) (w:=((blocks V).image Prod.fst).card)
    (t:=((blocks V).image Prod.snd).card) (W:=(halo (blocks V)).card)
    (card_pos.mpr hne) hpar (by omega) (by omega) (by omega)

/-- The board-level lower bound, without any geometric hypotheses. -/
theorem board_lower {n k : Nat} (hk : 0 < k) (h : feasible n k) :
    2*k+1+side (area k) ≤ n := by
  obtain ⟨M,V,hM,hn,hV,hk',hg⟩ := h
  have eM := (List.toFinset_card_of_nodup hM).trans hn
  have eV := (List.toFinset_card_of_nodup hV).trans hk'
  have hv : V.toFinset.Nonempty := card_pos.mp (by omega)
  have g : ∀ v ∈ V.toFinset, Good M.toFinset v := by
    intro v hv'
    exact good_of_seven M v (List.all_eq_true.mp hg v (List.mem_toFinset.mp hv'))
  have hb := volume_bound hv g
  rw [eM,eV] at hb
  exact hb

theorem base_mono_k {k j : Nat} (h : k ≤ j) : area k ≤ area j := by
  unfold area
  omega

/-- Even in the exceptional case, the uncorrected upper estimate holds. -/
theorem board_direct {n k : Nat} (hn : 0 < n) (h : feasible n k) : k ≤ direct n := by
  by_cases hk : 0 < k
  · have hb := board_lower hk h
    have hs := side_mono (a:=3*k) (b:=area k) (by omega) (by unfold area; omega)
    exact (base_iff hn hk).mp (by unfold base; omega)
  · omega

/-- The stronger estimate only needs the second family to be excluded. -/
theorem board_calculate {n k : Nat} (hn : 0 < n)
    (hf : ¬ family (6*n+7) 11) (h : feasible n k) : k ≤ calculate n := by
  by_cases hk : 0 < k
  · have hb := board_lower hk h
    apply (calculate_iff hn hk).mpr
    unfold threshold
    split
    · rename_i hob
      obtain ⟨ho,r,hr⟩ := hob
      obtain ⟨he,hp⟩ := second_params hr
      have hq := close_side (a:=3*k+1) (h:=6*r+4) (by omega) (by omega) (by omega)
      have hh : side (area k) = 2*(6*r+4) := by unfold area; rw [ho,hq]
      by_cases eq : 2*k+1+side (area k) = n
      · apply False.elim
        apply hf
        apply (family_iff (by decide : 11 < 12)).mpr
        refine ⟨r,?_⟩
        rw [← eq,hh,he]
        grind
      · omega
    · omega
  · omega

set_option maxRecDepth 6000 in
theorem witnesses :
    feasible 7 1 ∧
    feasible 10 2 ∧
    feasible 14 3 ∧
    feasible 16 4 ∧
    feasible 20 5 ∧
    feasible 22 6 ∧
    feasible 25 7 ∧
    feasible 27 8 ∧
    feasible 30 9 ∧
    feasible 32 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact ⟨[(-1,-1),(-1,0),(-1,1),(0,-1),(0,1),(1,0),(1,1)],
      [(0,0)],by decide +kernel⟩
  · exact ten_two
  · exact ⟨[(-1,-1),(-1,0),(-1,1),(-1,2),(-1,3),(0,-1),(0,1),(0,3),(1,0),(1,1),(1,3),(2,1),(2,2),(2,3)],
      [(0,0),(0,2),(1,2)],by decide +kernel⟩
  · exact ⟨[(-1,-1),(-1,0),(-1,1),(-1,2),(-1,3),(0,-1),(0,1),(0,3),(1,-1),(1,1),(1,3),(2,-1),(2,0),(2,1),(2,2),(2,3)],
      [(0,0),(0,2),(1,0),(1,2)],by decide +kernel⟩
  · exact ⟨[(-1,-1),(-1,0),(-1,1),(-1,2),(-1,3),(-1,4),(-1,5),(0,-1),(0,1),(0,3),(0,5),(1,0),(1,1),(1,3),(1,5),(2,1),(2,2),(2,3),(2,4),(2,5)],
      [(0,0),(0,2),(0,4),(1,2),(1,4)],by decide +kernel⟩
  · exact ⟨[(-1,-1),(-1,0),(-1,1),(-1,2),(-1,3),(-1,4),(-1,5),(0,-1),(0,1),(0,3),(0,5),(1,-1),(1,1),(1,3),(1,5),(2,-1),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5)],
      [(0,0),(0,2),(0,4),(1,0),(1,2),(1,4)],by decide +kernel⟩
  · exact ⟨[(-1,-1),(-1,0),(-1,1),(-1,2),(-1,3),(-1,4),(-1,5),(0,-1),(0,2),(0,5),(1,-1),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,2),(2,5),(3,1),(3,2),(3,3),(3,4),(3,5)],
      [(0,0),(0,1),(0,3),(0,4),(2,1),(2,3),(2,4)],by decide +kernel⟩
  · exact twentyseven_eight
  · exact ⟨[(-1,-1),(-1,0),(-1,1),(-1,2),(-1,3),(-1,4),(-1,5),(0,-1),(0,1),(0,3),(0,5),(1,-1),(1,1),(1,3),(1,5),(2,-1),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,2),(3,5),(4,1),(4,2),(4,3),(4,4),(4,5)],
      [(0,0),(0,2),(0,4),(1,0),(1,2),(1,4),(3,1),(3,3),(3,4)],by decide +kernel⟩
  · exact ⟨[(-1,-1),(-1,0),(-1,1),(-1,2),(-1,3),(-1,4),(-1,5),(0,-1),(0,1),(0,3),(0,5),(1,-1),(1,1),(1,3),(1,5),(2,-1),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,-1),(3,2),(3,5),(4,-1),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5)],
      [(0,0),(0,2),(0,4),(1,0),(1,2),(1,4),(3,0),(3,1),(3,3),(3,4)],by decide +kernel⟩

theorem feasible_upto_32 {n : Nat} (hn : 1 ≤ n) (hle : n ≤ 32) :
    feasible n (calculate n) := by
  have hl : n-1 ∈ List.range 32 := List.mem_range.mpr (by omega)
  have h : calculate n ∈ [0,0,0,0,0,0,1,1,1,2,2,2,2,3,3,4,4,4,4,5,5,6,6,6,7,7,8,8,8,9,9,10] := by
    rw [← first_values]
    exact List.mem_map.mpr ⟨n-1,hl,by rw [show n-1+1 = n by omega]⟩
  have hsmall : calculate n ≤ 10 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    omega
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := witnesses
  generalize he : calculate n = k at *
  have hk : 0 < k → 2*k+1+side (area k) ≤ n := by
    intro hp
    have ht := (calculate_iff hn hp).mp (Nat.le_of_eq he.symm)
    unfold threshold at ht
    omega
  have h5e : k = 5 → 20 ≤ n := by
    intro heq
    have ht := (calculate_iff hn (k:=5) (by decide)).mp (by omega)
    have ho : obstacle 5 := ⟨by decide,0,by decide⟩
    unfold threshold at ht
    rw [ite_eq_left ho] at ht
    exact Nat.le_trans (by decide +kernel) ht
  have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact zero_targets n
  · exact padding h1 (Nat.le_trans (by decide +kernel) (hk (by decide)))
  · exact padding h2 (Nat.le_trans (by decide +kernel) (hk (by decide)))
  · exact padding h3 (Nat.le_trans (by decide +kernel) (hk (by decide)))
  · exact padding h4 (Nat.le_trans (by decide +kernel) (hk (by decide)))
  · exact padding h5 (h5e rfl)
  · exact padding h6 (Nat.le_trans (by decide +kernel) (hk (by decide)))
  · exact padding h7 (Nat.le_trans (by decide +kernel) (hk (by decide)))
  · exact padding h8 (Nat.le_trans (by decide +kernel) (hk (by decide)))
  · exact padding h9 (Nat.le_trans (by decide +kernel) (hk (by decide)))
  · exact padding h10 (Nat.le_trans (by decide +kernel) (hk (by decide)))

theorem exact_upto_32_except_19 {n : Nat} (hn : 1 ≤ n) (hle : n ≤ 32) (hne : n ≠ 19) :
    feasible n (calculate n) ∧ ∀ k, feasible n k → k ≤ calculate n := by
  refine ⟨feasible_upto_32 hn hle, fun k h => board_calculate hn ?_ h⟩
  intro hf
  obtain ⟨r,hr⟩ := (family_iff (by decide : 11 < 12)).mp hf
  have hx : (12*r+11)*(12*r+11) = 144*(r*r)+264*r+121 := by grind
  have : r = 0 := by omega
  subst r
  omega

theorem exact_10 : feasible 10 2 ∧ ∀ k, feasible 10 k → k ≤ 2 := by
  have h := exact_upto_32_except_19 (n:=10) (by decide) (by decide) (by decide)
  rw [calculate_eq,ten_answer] at h
  exact h

theorem exact_27 : feasible 27 8 ∧ ∀ k, feasible 27 k → k ≤ 8 := by
  have h := exact_upto_32_except_19 (n:=27) (by decide) (by decide) (by decide)
  rw [calculate_eq,twentyseven_answer] at h
  exact h

#print axioms board_lower
#print axioms board_calculate
#print axioms exact_upto_32_except_19
#print axioms exact_10
#print axioms exact_27
end Sevens
