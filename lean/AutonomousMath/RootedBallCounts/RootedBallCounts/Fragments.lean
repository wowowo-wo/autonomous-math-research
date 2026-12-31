import RootedBallCounts.Growth

namespace RootedBallCounts
namespace Peeling
open SimpleGraph Finset Graphs
noncomputable section
open scoped Classical

variable {V D : Type} {W : D → Type} {G : SimpleGraph V} {R a : ℕ}

abbrev Token (V : Type) (W : D → Type) := V × V × (Σ d, W d)

def Decodes (K : ∀ d, SimpleGraph (W d)) (L : Finset (Token V W)) (x y : V) :=
  ∃ p d u v, (p,x,⟨d,u⟩) ∈ L ∧ (p,y,⟨d,v⟩) ∈ L ∧ (K d).Adj u v

def Local (S : Finset V) (L : Finset (Token V W)) :=
  ∀ t ∈ L, t.1 ∈ S ∧ t.2.1 ∈ S

theorem join {K : ∀ d, SimpleGraph (W d)} {B L : Finset (Token V W)}
    (sep : ∀ t ∈ B, ∀ s ∈ L, t.1 ≠ s.1) (x y : V) :
    Decodes K (B ∪ L) x y ↔ Decodes K B x y ∨ Decodes K L x y := by
  constructor
  · rintro ⟨p,d,u,v,l,r,h⟩
    rcases mem_union.mp l with l | l <;> rcases mem_union.mp r with r | r
    · exact .inl ⟨p,d,u,v,l,r,h⟩
    · exact False.elim (sep _ l _ r rfl)
    · exact False.elim (sep _ r _ l rfl)
    · exact .inr ⟨p,d,u,v,l,r,h⟩
  · rintro (⟨p,d,u,v,l,r,h⟩ | ⟨p,d,u,v,l,r,h⟩)
    · exact ⟨p,d,u,v,mem_union_left _ l,mem_union_left _ r,h⟩
    · exact ⟨p,d,u,v,mem_union_right _ l,mem_union_right _ r,h⟩

/-- Label just the desired subset of a numbered input chart. -/
theorem fragment {K : ∀ d, SimpleGraph (W d)} {root : ∀ d, W d}
    (allowed : Allowed K root R G) (p : V) (T : Finset V)
    (inside : ∀ x ∈ T, G.dist p x ≤ R) :
    ∃ B : Finset (Token V W), B.card ≤ T.card ∧
      (∀ t ∈ B, t.1 = p ∧ t.2.1 ∈ T) ∧
      ∀ x y, Decodes K B x y ↔ x ∈ T ∧ y ∈ T ∧ G.Adj x y := by
  obtain ⟨d,f,_⟩ := allowed p
  let g (x : T) := f.symm ⟨x,inside x x.property⟩
  let tag (x : T) : Token V W := (p,x.val,⟨d,g x⟩)
  let B := T.attach.image tag
  have edge (x y : T) : (K d).Adj (g x) (g y) ↔ G.Adj x.val y.val := by
    exact f.symm.map_adj_iff.trans induce_adj
  refine ⟨B,card_image_le.trans (le_of_eq card_attach),?_,?_⟩
  · intro t ht
    obtain ⟨x,_,rfl⟩ := mem_image.mp ht
    exact ⟨rfl,x.property⟩
  · intro x y
    constructor
    · rintro ⟨q,i,u,v,hx,hy,e⟩
      obtain ⟨a,_,ea⟩ := mem_image.mp hx
      obtain ⟨b,_,eb⟩ := mem_image.mp hy
      unfold tag at ea eb
      cases ea
      cases eb
      exact ⟨a.property,b.property,(edge a b).mp e⟩
    · rintro ⟨hx,hy,e⟩
      let a : T := ⟨x,hx⟩
      let b : T := ⟨y,hy⟩
      exact ⟨p,d,g a,g b,mem_image_of_mem tag (mem_attach _ a),
        mem_image_of_mem tag (mem_attach _ b),(edge a b).mpr e⟩

theorem peel {K : ∀ d, SimpleGraph (W d)} {root : ∀ d, W d}
    (allowed : Allowed K root R G) (conn : G.Connected) (hr : 1 ≤ R)
    (S : Finset V) (size : S.card ≤ a^R) :
    ∃ L : Finset (Token V W), L.card ≤ a*S.card ∧ Local S L ∧
      ∀ x y, Decodes K L x y ↔ x ∈ S ∧ y ∈ S ∧ G.Adj x y := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨p,hp⟩
    · exact ⟨∅,by simp,by simp [Local],by simp [Decodes]⟩
    obtain ⟨t,ht,b⟩ := slow_layer G hp hr size
    let A := patch G p S t
    let T := patch G p S (t+1)
    have sub : A ⊆ S := patch_subset hp t
    have sub' : T ⊆ S := patch_subset hp (t+1)
    have pa : p ∈ A := center_mem hp t
    have less : S \ A ⊂ S :=
      ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hp)).2 pa⟩
    obtain ⟨L,c,loc,dec⟩ := ih _ less ((card_le_card sdiff_subset).trans size)
    obtain ⟨B,cb,lb,db⟩ := fragment allowed p T
      (fun x hx => (patch_inside conn (t+1) x hx).trans ht)
    have sep : ∀ u ∈ B, ∀ v ∈ L, u.1 ≠ v.1 := by
      intro u hu v hv eq
      have e := (lb u hu).1
      have out := (mem_sdiff.mp (loc v hv).1).2
      exact out ((eq.symm.trans e).symm ▸ pa)
    refine ⟨B ∪ L,?_,?_,?_⟩
    · refine (card_union_le _ _).trans ((Nat.add_le_add (cb.trans b) c).trans ?_)
      rw [← Nat.mul_add, Nat.add_comm, card_sdiff_add_card_eq_card sub]
    · intro u hu
      rcases mem_union.mp hu with h | h
      · exact ⟨(lb u h).1.symm ▸ hp,sub' (lb u h).2⟩
      · exact ⟨sdiff_subset (loc u h).1,sdiff_subset (loc u h).2⟩
    · intro x y
      rw [join sep,db,dec]
      constructor
      · rintro (⟨hx,hy,e⟩ | ⟨hx,hy,e⟩)
        · exact ⟨sub' hx,sub' hy,e⟩
        · exact ⟨sdiff_subset hx,sdiff_subset hy,e⟩
      · rintro ⟨hx,hy,e⟩
        by_cases h : x ∈ A
        · exact .inl ⟨patch_mono hp t h,mem_filter.mpr ⟨hy,.inr ⟨x,h,e⟩⟩,e⟩
        by_cases k : y ∈ A
        · exact .inl ⟨mem_filter.mpr ⟨hx,.inr ⟨y,k,e.symm⟩⟩,patch_mono hp t k,e⟩
        exact .inr ⟨mem_sdiff.mpr ⟨hx,h⟩,mem_sdiff.mpr ⟨hy,k⟩,e⟩

end
end Peeling
end RootedBallCounts
