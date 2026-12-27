import R006Pieces
namespace Rect

theorem all_mem {α : Type} {a : Array α} {p : α → Bool} (h : a.all p = true)
    (v : α) (hv : v ∈ a) : p v = true := by
  obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp hv
  exact Array.all_eq_true.mp h i hi

theorem choice_exists (b : Bool) (t : Nat) : ∃ a ∈ choices b, ∃ n, a.ev n = t := by
  cases b
  · exact ⟨⟨0,1⟩,by simp [choices],t,by simp [M.ev]⟩
  cases t with
  | zero => exact ⟨⟨0,0⟩,by simp [choices],0,rfl⟩
  | succ n => exact ⟨⟨1,1⟩,by simp [choices],n,by simp [M.ev];omega⟩
theorem mask_exists (b : Mask) (t : U) : ∃ a ∈ masks b, ∃ u, a.ev u = t := by
  obtain ⟨i,hi,x,hx⟩ := choice_exists b.x t.x
  obtain ⟨j,hj,y,hy⟩ := choice_exists b.y t.y
  obtain ⟨l,hl,z,hz⟩ := choice_exists b.z t.z
  exact ⟨⟨i,j,l⟩,List.mem_flatMap.mpr ⟨_,hi,List.mem_flatMap.mpr ⟨_,hj,List.mem_map.mpr ⟨_,hl,rfl⟩⟩⟩,
    ⟨x,y,z⟩, by simp [Subst.ev,hx,hy,hz]⟩

def useRegion (A : Machine) (n : Nat) (p : V) (s : Group) : Prop :=
  ∃ r ∈ A, ∃ t, r.k.ev t = n ∧ r.p.ev t = p ∧ ∃ row ∈ r.fam, row.group t = s

theorem valid_live {A : Machine} {r : Region} {edges : List (Option Edge)}
    {t : U} {n : Nat} (e : r.k.ev t = n) (ok : validated A r edges = true)
    {row : Row} (hr : row ∈ r.fam) : Live n (r.p.ev t) (row.group t) := by
  have groups := (unand (unand ok).1).2
  have each := all_mem groups row hr
  obtain ⟨non,boxes⟩ := unand each
  have pos : 0 < row.size := by
    simp [Array.isEmpty] at non
    exact Array.size_pos_iff.mpr non
  have good (s : Seg) (hs : s ∈ row) := good_of e (all_mem boxes s hs)
  constructor
  · obtain ⟨x,hx⟩ := (good row[0] (Array.getElem_mem pos)).1
    exact ⟨x,_,Array.getElem_mem pos,hx⟩
  · rintro x ⟨s,hs,hx⟩
    exact (good s hs).2 _ hx

theorem valid_step {A : Machine} {r : Region} {edges : List (Option Edge)}
    {t : U} {n : Nat} (e : r.k.ev t = n) (ok : validated A r edges = true)
    {row : Row} (hr : row ∈ r.fam) {q : V} (hq : Board n q) (d : dist (r.p.ev t) q = 1) :
    ∃ i : Iso n, ∃ p' s, useRegion A n p' s ∧ i.toV p' = q ∧
      Reach n q (row.group t) (image i.toV s) := by
  obtain ⟨w,hw,rfl⟩ := exists_delta d
  obtain ⟨σ,hσ,u,rfl⟩ := mask_exists r.mask t
  have h : (σ,w) ∈ casesOf r.mask :=
    List.mem_flatMap.mpr ⟨σ,hσ,List.mem_map.mpr ⟨w,hw,rfl⟩⟩
  obtain ⟨ed,hed⟩ := pairs_forall (unand ok).2 _ h
  have ek : (r.k.app σ).ev u = n := by rw [ev_app];exact e
  let p := (r.p.app σ).shift (delta w)
  have ep : p.ev u = mv (r.p.ev (σ.ev u)) (delta w) := by simp [p]
  rw [← ep] at hq ⊢
  unfold transition at hed
  dsimp only at hed
  cases ed with
  | none => exact False.elim (out_of u ek hed hq)
  | some edge =>
    dsimp only at hed
    split at hed
    · contradiction
    next j hj =>
      obtain ⟨ab,c⟩ := unand hed
      obtain ⟨a,b⟩ := unand ab
      obtain ⟨h,hlink⟩ := pairs_forall c row (by simpa using hr)
      obtain ⟨next,hnext,reach⟩ := link_sound ek hlink
      have ke := eq_of u a
      rw [ev_app,ek] at ke
      have pe := pt_eq u b
      rw [ev_turn ek,pt_app] at pe
      exact ⟨orientation n edge.flip edge.swap,_,_,
        ⟨_,Array.mem_of_getElem? hj,_,ke,rfl,_,hnext,rfl⟩,pe,reach⟩

theorem initial_cover {n : Nat} (hn : 2 ≤ n) : ∃ i, i < 12 ∧ ∃ t, (initial i).ev t = n := by
  by_cases h : n < 12
  · refine ⟨n-2,by omega,⟨0,0,0⟩,?_⟩
    simp [initial,F.ev];omega
  refine ⟨10+(n-12)%2,by omega,⟨0,0,(n-12)/2⟩,?_⟩
  simp [initial,F.ev]
  omega

theorem machine_sound {h : Header} {b : ByteArray} (ok : h.all b = true)
    {n : Nat} (hn : 2 ≤ n) : Square n := by
  obtain ⟨starts,checks⟩ := unand ok
  have good (r : Region) (hr : r ∈ h.mach) : ∃ ed, validated h.mach r ed = true := by
    obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp hr
    have t := List.all_eq_true.mp checks i (List.mem_range.mpr hi)
    simp only [Header.check,Array.getElem?_eq_getElem hi] at t
    exact ⟨_,t⟩
  apply localSquare (f:=useRegion h.mach n)
  constructor
  · obtain ⟨i,hi,t,et⟩ := initial_cover hn
    have a := List.all_eq_true.mp starts i (List.mem_range.mpr hi)
    unfold Header.start at a
    split at a
    · contradiction
    next r hr =>
      have er := Array.mem_of_getElem? hr
      obtain ⟨ed,he⟩ := good _ er
      have pos := (unand (unand he).1).1
      simp [Array.isEmpty] at pos
      have hh : 0 < r.fam.size := Array.size_pos_iff.mpr pos
      refine ⟨_,r,er,t,(eq_of t (unand a).1).trans et,?_,r.fam[0],Array.getElem_mem hh,rfl⟩
      exact (pt_eq t (unand a).2).trans (by simp [Pt.ev])
  · rintro _ _ ⟨r,hr,t,e,rfl,row,hm,rfl⟩
    exact valid_live e (good r hr).choose_spec hm
  · rintro _ _ ⟨r,hr,t,e,rfl,row,hm,rfl⟩ q hq d
    exact valid_step e (good r hr).choose_spec hm hq d
end Rect
