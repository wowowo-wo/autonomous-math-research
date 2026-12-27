import R013Color

namespace Sevens
open Finset
set_option maxHeartbeats 1500000

theorem prod_west (X Y : Finset Int) :
    grow (X ×ˢ Y) west = strip X ×ˢ Y := by
  ext p
  rcases p with ⟨x,y⟩
  constructor
  · intro h
    rcases mem_union.mp h with h|h
    · obtain ⟨hx,hy⟩ := mem_product.mp h
      exact mem_product.mpr ⟨mem_union.mpr (Or.inl hx),hy⟩
    obtain ⟨p,hp,he⟩ := mem_image.mp h
    rw [← he]
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    exact mem_product.mpr ⟨mem_union.mpr (Or.inr (mem_image.mpr ⟨p.1,hx,rfl⟩)),hy⟩
  · intro h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    rcases mem_union.mp hx with hh|hh
    · exact mem_union.mpr (Or.inl (mem_product.mpr ⟨hh,hy⟩))
    obtain ⟨a,ha,he⟩ := mem_image.mp hh
    exact mem_union.mpr (Or.inr (mem_image.mpr ⟨(a,y),mem_product.mpr ⟨ha,hy⟩,
      Prod.ext he rfl⟩))

theorem prod_north (X Y : Finset Int) :
    grow (X ×ˢ Y) north = X ×ˢ strip Y := by
  ext p
  rcases p with ⟨x,y⟩
  constructor
  · intro h
    rcases mem_union.mp h with h|h
    · obtain ⟨hx,hy⟩ := mem_product.mp h
      exact mem_product.mpr ⟨hx,mem_union.mpr (Or.inl hy)⟩
    obtain ⟨p,hp,he⟩ := mem_image.mp h
    rw [← he]
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    exact mem_product.mpr ⟨hx,mem_union.mpr (Or.inr (mem_image.mpr ⟨p.2,hy,rfl⟩))⟩
  · intro h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    rcases mem_union.mp hy with hh|hh
    · exact mem_union.mpr (Or.inl (mem_product.mpr ⟨hx,hh⟩))
    obtain ⟨a,ha,he⟩ := mem_image.mp hh
    exact mem_union.mpr (Or.inr (mem_image.mpr ⟨(x,a),mem_product.mpr ⟨hx,ha⟩,
      Prod.ext rfl he⟩))

theorem prod_halo (X Y : Finset Int) :
    (halo (X ×ˢ Y)).card = (strip X).card * (strip Y).card := by
  rw [halo,prod_west,prod_north,card_product]

theorem prod_width {X Y : Finset Int} {h : Nat}
    (hx : X.card = h) (hy : Y.card = h) (hne : 0 < h)
    (hs : (halo (X ×ˢ Y)).card ≤ (h+1)*(h+1)) :
    (strip X).card = h+1 ∧ (strip Y).card = h+1 := by
  rw [prod_halo] at hs
  have sx := strip_low (X:=X) (card_pos.mp (by omega))
  have sy := strip_low (X:=Y) (card_pos.mp (by omega))
  rw [hx] at sx
  rw [hy] at sy
  have eq : ∀ a b : Nat, h+1 ≤ a → h+1 ≤ b → a*b ≤ (h+1)*(h+1) → a = h+1 := by
    intro a b ha hb hprod
    by_cases he : a = h+1
    · exact he
    have hm := Nat.mul_lt_mul_of_pos_right (by omega : h+1 < a) (by omega : 0 < h+1)
    have hl := Nat.mul_le_mul_left a hb
    omega
  exact ⟨eq _ _ sx sy hs, eq _ _ sy sx (by rw [Nat.mul_comm]; exact hs)⟩

theorem quad_contains {u b : Point} (h : quad b ⊆ quad u) : b = u := by
  have h₁ := in_quad.mp (h (show b ∈ quad b by simp [quad]))
  have h₂ := in_quad.mp (h (show (b.1+1,b.2+1) ∈ quad b by simp [quad]))
  simp only at h₂
  apply Prod.ext <;> omega

theorem air_space {M V : Finset Point} {u b : Point}
    (hg : ∀ v ∈ V, Good M v) (hu : u ∈ V) (hb : b ∉ V)
    (hbM : b ∉ M) (ht : (blocks (V.erase u)).card ≤ 3*(V.erase u).card) :
    ¬ quad b ⊆ blocks V := by
  intro hsub
  have hg' : ∀ v ∈ V.erase u, Good M v := fun v hv => hg v (mem_erase.mp hv).2
  apply hb
  suffices b = u by rw [this]; exact hu
  apply quad_contains
  intro p hp
  obtain ⟨v,hv,hpv⟩ := mem_biUnion.mp (hsub hp)
  by_cases he : v = u
  · subst v; exact hpv
  have hnear : near v b := by
    rw [in_quad] at hp hpv
    unfold near
    omega
  have hb' := tight_blank hg' ht (mem_erase.mpr ⟨he,hv⟩) hnear hbM
  exact False.elim (hb (mem_erase.mp hb').2)

theorem edge_needed {X Y : Finset Int} {u b : Point}
    (hQ : quad u ⊆ X ×ˢ Y) (hmiss : ¬ quad b ⊆ X ×ˢ Y) (hbu : near u b) :
    (u.1-1 ∉ X ∨ u.1+2 ∉ X) ∨ (u.2-1 ∉ Y ∨ u.2+2 ∉ Y) := by
  obtain ⟨hx,hy⟩ := mem_product.mp (hQ (show u ∈ quad u by simp [quad]))
  obtain ⟨hx',hy'⟩ := mem_product.mp
    (hQ (show (u.1+1,u.2+1) ∈ quad u by simp [quad]))
  simp only at hx' hy'
  by_contra he
  apply hmiss
  intro p hp
  rw [in_quad] at hp
  unfold near at hbu
  apply mem_product.mpr
  have cx : p.1 = u.1-1 ∨ p.1 = u.1 ∨ p.1 = u.1+1 ∨ p.1 = u.1+2 := by omega
  have cy : p.2 = u.2-1 ∨ p.2 = u.2 ∨ p.2 = u.2+1 ∨ p.2 = u.2+2 := by omega
  constructor
  · rcases cx with h|h|h|h <;> rw [h] <;> grind
  · rcases cy with h|h|h|h <;> rw [h] <;> grind

theorem color_clash {M V : Finset Point} {u b : Point} {h : Nat}
    (hg : ∀ v ∈ V, Good M v) (hu : u ∈ V) (hb : b ∉ V)
    (hbM : b ∉ M) (hub : near u b)
    (harea : (blocks V).card = 3*V.card+1)
    {X Y : Finset Int} (hprod : blocks V = X ×ˢ Y)
    (hx : X.card = h) (hy : Y.card = h) (hh : h%3 = 1)
    (hs : (halo (blocks V)).card ≤ (h+1)*(h+1)) : False := by
  have hc := isolated_size hg hu hb hub hbM
  have hU := card_erase_add_one hu
  have ht : (blocks (V.erase u)).card ≤ 3*(V.erase u).card := by omega
  have hnot := air_space hg hu hb hbM ht
  have hsub : quad u ⊆ blocks V := fun _ hp => mem_biUnion.mpr ⟨u,hu,hp⟩
  rw [hprod] at hsub hnot hs
  have hor := edge_needed hsub hnot hub
  obtain ⟨hXL,hYL⟩ := prod_width hx hy (by omega) hs
  obtain ⟨h1,h2⟩ := mem_product.mp (hsub (show u ∈ quad u by simp [quad]))
  obtain ⟨h3,h4⟩ := mem_product.mp
    (hsub (show (u.1+1,u.2+1) ∈ quad u by simp [quad]))
  obtain ⟨s,hs1,hs2⟩ := axis_color hh h1 h3 hx hXL
  obtain ⟨t,ht1,ht2⟩ := axis_color hh h2 h4 hy hYL
  have hbig : (∑ p ∈ blocks V, ink s t p) ≠ 0 := by
    rw [hprod,ink_product]
    exact mul_ne_zero hs1 ht1
  have hsmall : (∑ p ∈ quad u, ink s t p) = 0 := by
    rw [quad_prod,ink_product,sum_two,sum_two]
    rcases hor with h|h
    · rw [hs2 h,zero_mul]
    · rw [ht2 h,mul_zero]
  have hg' : ∀ v ∈ V.erase u, Good M v := fun v hv => hg v (mem_erase.mp hv).2
  have hd := missing_pair hg hu hb hub hbM
  have he : blocks V = quad u ∪ blocks (V.erase u) := by
    unfold blocks
    rw [← biUnion_insert,insert_erase hu]
  apply hbig
  rw [he,sum_union hd,hsmall,tight_color hg' ht,add_zero]

theorem square_rigidity {M V : Finset Point} {h : Nat}
    (hg : ∀ v ∈ V, Good M v) (ho : V.card%2 = 1)
    (hsq : 3*V.card+1 = h*h) (hh : h%3 = 1)
    (hm : M.card ≤ 2*V.card+1+2*h) : False := by
  have hne : V.Nonempty := card_pos.mp (by omega)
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
  let X := (blocks V).image Prod.fst
  let Y := (blocks V).image Prod.snd
  change (blocks V).card + X.card + Y.card + 1 ≤ (halo (blocks V)).card at he
  change (blocks V).card ≤ X.card * Y.card at hb
  obtain ⟨hx,hy⟩ := square_box (h:=h) (w:=X.card) (t:=Y.card) (by omega) (by omega)
  rw [hx,hy] at hb he
  have harea : (blocks V).card = 3*V.card+1 := by omega
  have hprod : blocks V = X ×ˢ Y := by
    apply eq_of_subset_of_card_le
    · intro v hv
      exact mem_product.mpr ⟨mem_image.mpr ⟨v,hv,rfl⟩,mem_image.mpr ⟨v,hv,rfl⟩⟩
    · rw [card_product,hx,hy]
      omega
  have hhalo : (halo (blocks V)).card ≤ (h+1)*(h+1) := by
    have : (h+1)*(h+1) = h*h+2*h+1 := by grind
    omega
  have ha : ∃ b ∈ halo (blocks V), b ∉ M ∪ V := by
    by_contra hnone
    have hs : halo (blocks V) ⊆ M ∪ V := by
      intro b hb'
      by_contra h'
      exact hnone ⟨b,hb',h'⟩
    have := card_le_card hs
    omega
  obtain ⟨b,hb',hnot⟩ := ha
  obtain ⟨u,hu,hub⟩ := halo_near hb'
  have hbm : b ∉ M := fun h => hnot (mem_union.mpr (Or.inl h))
  have hbv : b ∉ V := fun h => hnot (mem_union.mpr (Or.inr h))
  exact color_clash hg hu hbv hbm hub harea hprod hx hy hh hhalo

/-- Every board satisfies the complete threshold, including the additional
unit for odd k with 3*k+1 a square of side 4 modulo 6. -/
theorem board_threshold {n k : Nat} (hk : 0 < k) (hf : feasible n k) :
    threshold k ≤ n := by
  have hsimple := board_lower hk hf
  unfold threshold
  split
  · rename_i hobs
    obtain ⟨ho,r,hr⟩ := hobs
    have hh : area k = (6*r+4)*(6*r+4) := by unfold area; rw [ho]; exact hr
    have hside := close_side (a:=area k) (h:=6*r+4) (by unfold area; omega)
      (by omega) (by omega)
    rw [hside]
    by_contra h
    obtain ⟨M,V,hM,hn,hV,hk',hg⟩ := hf
    have eM := (List.toFinset_card_of_nodup hM).trans hn
    have eV := (List.toFinset_card_of_nodup hV).trans hk'
    have g : ∀ v ∈ V.toFinset, Good M.toFinset v := by
      intro v hv'
      exact good_of_seven M v (List.all_eq_true.mp hg v (List.mem_toFinset.mp hv'))
    exact square_rigidity (h:=6*r+4) g (by omega) (by omega) (by omega) (by omega)
  · omega

/-- Upper bound for the number of sevens for every positive mine count. -/
theorem board_upper {n k : Nat} (hn : 0 < n) (hf : feasible n k) :
    k ≤ calculate n := by
  by_cases hk : 0 < k
  · exact (calculate_iff hn hk).mpr (board_threshold hk hf)
  · omega

theorem exact_upto_32 {n : Nat} (hn : 1 ≤ n) (hle : n ≤ 32) :
    feasible n (calculate n) ∧ ∀ k, feasible n k → k ≤ calculate n :=
  ⟨feasible_upto_32 hn hle, fun _ hf => board_upper hn hf⟩

theorem exact_19 : feasible 19 4 ∧ ∀ k, feasible 19 k → k ≤ 4 := by
  have h := exact_upto_32 (n:=19) (by decide) (by decide)
  rw [show calculate 19 = 4 by decide +kernel] at h
  exact h

#print axioms square_rigidity
#print axioms board_threshold
#print axioms board_upper
#print axioms exact_upto_32
#print axioms exact_19
end Sevens
