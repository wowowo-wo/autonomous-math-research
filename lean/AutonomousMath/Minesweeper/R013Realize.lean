import R013Shape
namespace Sevens
open Finset
set_option maxHeartbeats 1200000

/- Geometry used both for assembling the target set and for testing its halo. -/
private theorem near_self' (v : Point) : near v v := by unfold near; omega
private theorem near_rev {v w : Point} (h : near v w) : near w v := by
  unfold near at *
  omega

private theorem overlap_quad {v w : Point} (h : near v w) :
    ∃ z, z ∈ quad v ∧ z ∈ quad w := by
  refine ⟨(max v.1 w.1, max v.2 w.2), ?_⟩
  unfold near at h
  simp only [in_quad]
  omega

private theorem in_halo {S : Finset Point} {v w : Point} (hv : quad v ⊆ S)
    (h : near v w) : w ∈ halo S := by
  obtain ⟨z,hz,hzw⟩ := overlap_quad h
  have hs := hv hz
  let b := (w.1,z.2)
  have hb : b ∈ grow S west := by
    apply mem_union.mpr
    rw [in_quad] at hzw
    by_cases hx : z.1 = w.1
    · have e : b = z := Prod.ext hx.symm rfl
      exact Or.inl (e.symm ▸ hs)
    · exact Or.inr (mem_image.mpr ⟨z,hs,Prod.ext (by simp [west,b]; omega) rfl⟩)
  apply mem_union.mpr
  rw [in_quad] at hzw
  by_cases hy : z.2 = w.2
  · have e : b = w := Prod.ext rfl hy
    exact Or.inl (e ▸ hb)
  · exact Or.inr (mem_image.mpr ⟨b,hb,Prod.ext rfl (by simp [north,b]; omega)⟩)

private theorem mem_neighbors' (v w : Point) :
    w ∈ neighbors v ↔ w ≠ v ∧ near v w := by
  rcases v with ⟨x,y⟩
  rcases w with ⟨a,b⟩
  simp [neighbors,near]
  omega

private theorem neighbor_nodup (v : Point) : (neighbors v).Nodup := by
  rcases v with ⟨x,y⟩
  simp [neighbors]; omega

/- Good alone does not specify that the exceptional neighbor is clear. -/
private def Paired (B : Finset Point) (v : Point) : Prop :=
  ∃ b ∈ B, b ≠ v ∧ near v b ∧ ∀ w ∈ B, w ≠ v → near v w → w = b

private theorem realize_one {B S : Finset Point} {v : Point}
    (hv : v ∈ B) (cov : quad v ⊆ S) (pair : Paired B v) :
    seven (halo S \ B).toList v = true := by
  let M := halo S \ B
  let L := (neighbors v).filter (fun x => !(M.toList.contains x))
  obtain ⟨b,hb,hne,hn,hu⟩ := pair
  have clear (a : Point) : M.toList.contains a = false ↔ a ∉ M := by simp
  have eq : L.toFinset = {b} := by
    ext w
    simp only [L, List.mem_toFinset, List.mem_filter, mem_neighbors', mem_singleton,
      Bool.not_eq_true', clear]
    constructor
    · rintro ⟨⟨hd,hw⟩,hm⟩
      apply hu w _ hd hw
      by_contra h
      exact hm (mem_sdiff.mpr ⟨in_halo cov hw,h⟩)
    · rintro rfl
      exact ⟨⟨hne,hn⟩,fun he => (mem_sdiff.mp he).2 hb⟩
  have nd : L.Nodup := (neighbor_nodup v).filter _
  have len : L.length = 1 := by rw [← List.toFinset_card_of_nodup nd,eq]; simp
  have ht := filter_partition (neighbors v) M.toList.contains
  have ht' : ((neighbors v).filter M.toList.contains).length + L.length = 8 := ht
  have h7 : ((neighbors v).filter M.toList.contains).length = 7 := by omega
  change seven M.toList v = true
  simp only [seven, h7, beq_self_eq_true, Bool.and_true]
  simp [M,hv]


/- B records all the blank cells we must reserve. Its only possible member
   outside V is the spare point u, and only in the odd case. -/
private def Packed (u : Point) (S : Finset Point) (k : Nat) : Prop :=
  ∃ V B : Finset Point,
    V.card = k ∧ B.card = k + k%2 ∧ V ⊆ B ∧ B ⊆ halo S ∧
    (∀ v ∈ V, quad v ⊆ S ∧ Paired B v) ∧
    (∀ w ∈ B, w ∉ V → k%2 = 1 ∧ w = u)

private theorem halo_mono' {S T : Finset Point} (h : S ⊆ T) : halo S ⊆ halo T := by
  have mono {R Q : Finset Point} (i : R ⊆ Q) (f : Point → Point) :
      grow R f ⊆ grow Q f := union_subset_union i (image_mono f i)
  exact mono (mono h west) north

private theorem two_paired {v w : Point} (hn : near v w) (hd : v ≠ w) :
    ∀ x ∈ ({v,w} : Finset Point), Paired {v,w} x := by
  intro x hx
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl
  · refine ⟨w, by simp, hd.symm, hn, ?_⟩
    intro a ha ne _
    exact (mem_singleton.mp ((mem_insert.mp ha).resolve_left ne))
  · refine ⟨v, by simp, hd, near_rev hn, ?_⟩
    intro a ha ne _
    exact (mem_insert.mp ha).resolve_right (fun ht => ne (mem_singleton.mp ht))

private theorem paired_join {B W : Finset Point} {x : Point}
    (hb : x ∈ B) (hp : Paired B x) (hs : ∀ v ∈ B, ∀ w ∈ W, ¬ near v w) :
    Paired (B ∪ W) x := by
  obtain ⟨b,hb',hne,hn,hu⟩ := hp
  refine ⟨b,mem_union.mpr (.inl hb'),hne,hn,?_⟩
  intro w hw hne' hn'
  exact hu w ((mem_union.mp hw).resolve_right (fun h => hs x hb w h hn')) hne' hn'

private theorem packed_pair {u : Point} {S : Finset Point} {k : Nat}
    (prev : Packed u S k) (v w : Point) (hn : near v w) (hne : v ≠ w)
    (hd : Disjoint S (quad v ∪ quad w))
    (safe : k%2 = 1 → ¬ near v u ∧ ¬ near w u) :
    Packed u (S ∪ (quad v ∪ quad w)) (k+2) := by
  obtain ⟨V,B,cV,cB,sub,hs,cover,extra⟩ := prev
  let T : Finset Point := {v,w}
  let U := quad v ∪ quad w
  have tc : T.card = 2 := by simp [T,hne]
  have tcov (x : Point) (hx : x ∈ T) : quad x ⊆ U := by
    rcases mem_insert.mp hx with he|hm
    · rw [he]; exact subset_union_left
    · rw [mem_singleton.mp hm]; exact subset_union_right
  have far : ∀ y ∈ B, ∀ x ∈ T, ¬ near y x := by
    intro y hy x hx hnear
    by_cases e : y ∈ V
    · obtain ⟨z,hzy,hzx⟩ := overlap_quad hnear
      exact disjoint_left.mp hd ((cover y e).1 hzy) (tcov x hx hzx)
    · obtain ⟨hodd,rfl⟩ := extra y hy e
      rcases mem_insert.mp hx with he|hm
      · rw [he] at hnear; exact (safe hodd).1 (near_rev hnear)
      · rw [mem_singleton.mp hm] at hnear; exact (safe hodd).2 (near_rev hnear)
  have db : Disjoint B T :=
    disjoint_left.mpr (fun {_} hx ht => far _ hx _ ht (near_self' _))
  have dv : Disjoint V T := Disjoint.mono_left sub db
  refine ⟨V ∪ T, B ∪ T, ?_, ?_, union_subset_union sub (Subset.refl _), ?_, ?_, ?_⟩
  · rw [card_union_of_disjoint dv, cV, tc]
  · rw [card_union_of_disjoint db, cB, tc]; omega
  · intro x hx
    rcases mem_union.mp hx with hy|ht
    · exact halo_mono' subset_union_left (hs hy)
    · exact in_halo (Subset.trans (tcov _ ht) subset_union_right) (near_self' x)
  · intro x hx
    rcases mem_union.mp hx with hv|ht
    · exact ⟨Subset.trans (cover x hv).1 subset_union_left,
        paired_join (sub hv) (cover x hv).2 far⟩
    · refine ⟨Subset.trans (tcov _ ht) subset_union_right,?_⟩
      rw [union_comm]
      exact paired_join ht (two_paired hn hne x ht)
        (fun a ha b hb hz => far b hb a ha (near_rev hz))
  · intro y hy hy'
    have hh : y ∉ T := fun ht => hy' (mem_union.mpr (.inr ht))
    obtain ⟨hodd,hu⟩ := extra y ((mem_union.mp hy).resolve_right hh)
      (fun hv => hy' (mem_union.mpr (.inl hv)))
    exact ⟨by omega,hu⟩

private theorem packed_of_layout {u : Point} {S : Finset Point} {k : Nat}
    (hl : Layout u S k) : Packed u S k := by
  induction hl with
  | empty =>
    exact ⟨∅,∅,by simp⟩
  | single v hne hn =>
    refine ⟨{v},{v,u},by simp,by simp [hne.symm],by simp,?_,?_,?_⟩
    · intro w hw
      rcases mem_insert.mp hw with hv|hu
      · rw [hv]; exact in_halo (Subset.refl _) (near_self' v)
      · rw [mem_singleton.mp hu]; exact in_halo (Subset.refl _) hn
    · intro w hw
      rw [mem_singleton.mp hw]
      exact ⟨Subset.refl _, two_paired hn hne.symm v (by simp)⟩
    · intro w hw hv
      exact ⟨rfl,mem_singleton.mp ((mem_insert.mp hw).resolve_left
          (fun he => hv (mem_singleton.mpr he)))⟩
  | addH _ v hd safe ih =>
    exact packed_pair ih v (v.1+1,v.2) (by unfold near; simp; omega)
      (by simp [Prod.ext_iff]) hd safe
  | addV _ v hd safe ih =>
    exact packed_pair ih v (v.1,v.2+1) (by unfold near; simp; omega)
      (by simp [Prod.ext_iff]) hd safe

/-- A tiled region with sufficiently small halo gives an actual Minesweeper board.
    Fill exactly the halo outside the reserved blank set, then pad far away. -/
theorem realize {u : Point} {S : Finset Point} {k : Nat}
    (hl : Layout u S k) (hv : (halo S).card ≤ threshold k + k + k%2) :
    feasible (threshold k) k := by
  obtain ⟨V,B,cV,cB,sub,hs,cover,_⟩ := packed_of_layout hl
  let M := halo S \ B
  have hm : M.card + B.card = (halo S).card := card_sdiff_add_card_eq_card hs
  apply padding (m := M.card) _ (by omega)
  refine ⟨M.toList, V.toList, M.nodup_toList, M.length_toList,
    V.nodup_toList, V.length_toList.trans cV, List.all_eq_true.mpr ?_⟩
  intro v mem
  have h := mem_toList.mp mem
  exact realize_one (sub h) (cover v h).1 (cover v h).2

#print axioms realize
end Sevens
