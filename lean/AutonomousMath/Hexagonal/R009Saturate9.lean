import R009Cross9
namespace Hex.Bands
open Tree
theorem starCover {a b : Tree} (g : (merge a b).Built) (m : (merge a b).mass=32)
    {p : V} (h : Adj a.root p ∨ Adj b.root p) :
    p ∈ b.star ++ a.star := by
  obtain ⟨i,j,eq,pa,pb,ad,ma,_,mb,da,db⟩ := splitLarge g (by omega)
  cases eq
  obtain ⟨i,di⟩ := direction ad
  have sub : (b.star ++ a.star).Sublist (merge a b).cells := b.star_sub.append a.star_sub
  have bound (x : V) (hx : x ∈ b.star ++ a.star) :
      Hex.sub x a.root ∈ stencil [off i] := by
    rcases List.mem_append.mp hx with u|u
    · rcases List.mem_append.mp u with e|e
      · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp e
        exact beyond (List.mem_singleton.mpr di) (child pb.1 hc).2
      rw [List.mem_singleton.mp e]
      exact next ad
    rcases List.mem_append.mp u with e|e
    · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp e
      exact next (child pa.1 hc).2
    rw [List.mem_singleton.mp e]
    exact center _
  apply Classical.byContradiction
  intro no
  have nd := List.nodup_cons.mpr ⟨no,List.Nodup.sublist sub g.2⟩
  have v := count (p:=a.root) (m:=stencil [off i]) nd (by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact h.elim (fun e => next e) (fun e => beyond (List.mem_singleton.mpr di) e)
    exact bound _ hx)
  simp only [List.length_cons,List.length_append,star_len,da,db] at v
  have := single i
  omega

def layer (t : Tree) := t.kids.map root
theorem layerSub (t : Tree) : (layer t).Sublist t.cells :=
  (List.sublist_append_left _ _).trans t.star_sub

theorem layerAdj {t : Tree} (h : t.legal) {x : V} (hx : x ∈ layer t) : Adj t.root x := by
  obtain ⟨c,u,rfl⟩ := List.mem_map.mp hx
  exact (child h u).2

theorem layersSub (t : Tree) :
    (t.kids.flatMap layer ++ t.star).Perm t.halo := by
  unfold halo star
  rw [← List.append_assoc]
  apply List.Perm.append_right
  induction t.kids with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons,List.map_cons,List.append_assoc]
    change (layer a ++ (l.flatMap layer ++ a.root :: l.map root)).Perm
      (layer a ++ a.root :: l.flatMap star)
    apply List.Perm.append_left
    apply List.Perm.trans _ (ih.cons a.root)
    exact List.perm_middle

theorem escape {a b c : Tree} (g : (merge a b).Built) (m : (merge a b).mass=32)
    (hc : c ∈ a.kids) {x : V} (hx : x ∈ layer c) :
    ¬Adj a.root x ∧ ¬Adj b.root x := by
  have h : x ∈ a.kids.flatMap layer := List.mem_flatMap.mpr ⟨c,hc,hx⟩
  have d := List.nodup_append.mp (show (b.cells ++ a.cells).Nodup from g.2)
  have hn := (layersSub a).nodup_iff.mpr (List.Nodup.sublist (halo_sub a) d.2.1)
  have k : x ∈ a.cells :=
    (halo_sub a).subset ((layersSub a).subset (List.mem_append_left _ h))
  have bad : ¬(Adj a.root x ∨ Adj b.root x) := by
    intro e
    rcases List.mem_append.mp (starCover g m e) with f|f
    · exact d.2.2 x (b.star_sub.subset f) x k rfl
    exact (List.nodup_append.mp hn).2.2 x h x f rfl
  exact ⟨fun e => bad (.inl e), fun e => bad (.inr e)⟩
#print axioms escape
end Hex.Bands
