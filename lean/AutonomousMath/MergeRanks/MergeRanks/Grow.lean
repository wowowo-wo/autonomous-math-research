import MergeRanks.Blocks
/-!
# Growing an induced sample

From one or two adjacent vertices, first choose a representative of
every missing component. At each later step add a vertex adjacent
to a chosen one. Every component represented in the sample then
contributes exactly one color to a finest stable coloring.
-/
namespace MergeRanks
open Finset
variable {V : Type*} [DecidableEq V] {G : V → V → Prop} {S W T : Finset V}
  {f : V → V} {x y : V} {k u : ℕ}

theorem Few.mono (h : Few G S u) (e : u ≤ k) : Few G S k :=
  fun g hg => (h g hg).trans e

theorem Few.insert_adj (h : Few G S u) (hx : x ∈ S) (e : G x y) : Few G (insert y S) u := by
  intro g hg
  have he : g y ∈ S.image g := mem_image.mpr
    ⟨x,hx,hg x (mem_insert_of_mem hx) y (mem_insert_self _ _) e⟩
  rw [image_insert, insert_eq_of_mem he]
  exact h g (hg.restrict (subset_insert _ _))

theorem Few.insert_one (h : Few G S u) (y : V) : Few G (insert y S) (u+1) := by
  intro g hg
  rw [image_insert]
  exact (card_insert_le _ _).trans (Nat.succ_le_succ (h g (hg.restrict (subset_insert _ _))))

theorem few_singleton (G : V → V → Prop) (x : V) : Few G {x} 1 := by
  intro g _
  simp

/-- A single growth step. The quantity b is the number of vertices in
the starting pair beyond its first vertex, or zero for a single root. -/
private theorem step (h : Blocks G W f) (ss : S ⊆ W) {b : ℕ}
    (he : S.card < W.card)
    (hf : Few G S (S.image f).card)
    (hc : (S.image f).card + b = S.card ∨ S.image f = W.image f) :
    ∃ j ∈ W, j ∉ S ∧ Few G (insert j S) ((insert j S).image f).card ∧
      (((insert j S).image f).card + b = (insert j S).card ∨ (insert j S).image f = W.image f) := by
  by_cases eq : S.image f = W.image f
  · obtain ⟨y,hy,ny⟩ := exists_mem_notMem_of_card_lt_card he
    have fy := mem_image_of_mem f hy
    rw [← eq] at fy
    obtain ⟨x,hx,ex⟩ := mem_image.mp fy
    obtain ⟨i,hi,j,hj,nj,e⟩ := h.cross S ss x hx y hy ny ex
    have a := mem_image_of_mem f hj
    rw [← eq] at a
    refine ⟨j,hj,nj,?_,Or.inr ?_⟩
    · rw [image_insert, insert_eq_of_mem a]
      exact hf.insert_adj hi e
    · rw [image_insert, insert_eq_of_mem a, eq]
  · have nsub : ¬ W.image f ⊆ S.image f :=
      fun e => eq (Subset.antisymm (image_mono f ss) e)
    obtain ⟨v,hv,nv⟩ := not_subset.mp nsub
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    have nj : j ∉ S := fun p => nv (mem_image_of_mem f p)
    refine ⟨j,hj,nj,?_,Or.inl ?_⟩
    · rw [image_insert, card_insert_of_notMem nv]
      exact hf.insert_one j
    · rw [image_insert, card_insert_of_notMem nv, card_insert_of_notMem nj]
      have := hc.resolve_right eq
      omega

private theorem grow {S : Finset V} (h : Blocks G W f) (ss : S ⊆ W) {b : ℕ}
    (hs : S.card ≤ k) (hw : k ≤ W.card) (hk : (W.image f).card+b ≤ k)
    (hf : Few G S (S.image f).card)
    (hc : (S.image f).card + b = S.card ∨ S.image f = W.image f) :
    ∃ T, S ⊆ T ∧ T ⊆ W ∧ T.card = k ∧ T.image f = W.image f ∧ Few G T (W.image f).card := by
  by_cases eq : S.card = k
  · have e : S.image f = W.image f := by
      rcases hc with p|p
      · exact eq_of_subset_of_card_le (image_mono f ss) (by omega)
      exact p
    exact ⟨S,Subset.rfl,ss,eq,e, e ▸ hf⟩
  obtain ⟨j,hj,nj,hf',hc'⟩ := step h ss (by omega) hf hc
  have ej := card_insert_of_notMem nj
  obtain ⟨T,hT,tw,hk',he,ht⟩ :=
    grow h (insert_subset hj ss) (by omega) hw hk hf' hc'
  exact ⟨T,(subset_insert _ _).trans hT,tw,hk',he,ht⟩
termination_by k - S.card
decreasing_by omega

theorem Blocks.sample (h : Blocks G W f) (hx : x ∈ W) (hw : k ≤ W.card)
    (hk : (W.image f).card ≤ k) :
    ∃ T, x ∈ T ∧ T ⊆ W ∧ T.card = k ∧ T.image f = W.image f ∧ Few G T (W.image f).card := by
  have hs : 1 ≤ (W.image f).card := card_pos.mpr ⟨_,mem_image_of_mem f hx⟩
  obtain ⟨T,hT,ht⟩ := grow h (singleton_subset_iff.mpr hx)
    (by simpa using hs.trans hk) hw (b:=0) hk (by simpa using few_singleton G x) (Or.inl (by simp))
  exact ⟨T,hT (mem_singleton_self _),ht⟩

theorem Blocks.pair (h : Blocks G W f) (hx : x ∈ W) (hy : y ∈ W) (ne : x ≠ y) (a : G x y)
    (hw : k ≤ W.card) (hk : (W.image f).card < k) :
    ∃ T, x ∈ T ∧ y ∈ T ∧ T ⊆ W ∧ T.card = k ∧ Few G T (W.image f).card := by
  have hs : 1 ≤ (W.image f).card := card_pos.mpr ⟨_,mem_image_of_mem f hx⟩
  have he := h.stable x hx y hy a
  have hc : (insert y {x} : Finset V).card = 2 := by simp [ne.symm]
  obtain ⟨T,hT,ht,tk,_,hf⟩ := grow h (insert_subset hy (singleton_subset_iff.mpr hx))
    (by rw [hc]; omega) hw (b:=1) hk
    (by simpa [← he] using (few_singleton G x).insert_adj (mem_singleton_self x) a)
    (Or.inl (by rw [hc];simp [← he]))
  exact ⟨T,hT (by simp),hT (by simp),ht,tk,hf⟩

end MergeRanks
