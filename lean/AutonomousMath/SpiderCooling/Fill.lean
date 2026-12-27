import Reserve
namespace Cooling65.Packing
def block (u : Seg) := List.range' u.x u.w
theorem blockMem {u : Seg} {i : Nat} :
    i ∈ block u ↔ u.x ≤ i ∧ i < u.stop := List.mem_range'_1

theorem noOverlap {x y : Seg} (d : Apart x y) {i : Nat}
    (a : i ∈ block x) (b : i ∈ block y) : False := by
  rw [blockMem] at a b
  unfold Apart Seg.stop at *
  omega

theorem sameSize {M N : List Nat} (p : M.Nodup) (q : N.Nodup)
    (sub : M ⊆ N) (len : M.length=N.length) : M.Perm N := by
  apply (List.perm_ext_iff_of_nodup p q).mpr
  intro x
  refine ⟨fun e => sub e,?_⟩
  intro e
  by_cases h : x ∈ M
  · exact h
  have bad := (List.nodup_cons.mpr ⟨h,p⟩).length_le_of_subset (show x::M ⊆ N by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact e
    exact sub hy)
  rw [List.length_cons] at bad;omega

variable {ids : List Nat} {s : Nat → Seg} {n : Nat}

structure Tiling (ids : List Nat) (s : Nat → Seg) (n : Nat) : Prop where
  nd : ids.Nodup
  bound : ∀ a∈ids, (s a).stop ≤ n
  dis : ∀ a∈ids, ∀ b∈ids, a≠b → Apart (s a) (s b)
  total : sum ids (fun a => (s a).w)=n

theorem paved (h : Tiling ids s n) :
    (ids.flatMap fun a => block (s a)).Perm (List.range n) := by
  obtain ⟨nd,bd,dis,total⟩ := h
  apply sameSize _ List.nodup_range
  · intro i hi
    obtain ⟨a,ha,u⟩ := List.mem_flatMap.mp hi
    exact List.mem_range.mpr (Nat.lt_of_lt_of_le (blockMem.mp u).2 (bd a ha))
  · rw [List.length_range,← total]
    clear nd bd dis total
    induction ids with
    | nil => rfl
    | cons a l ih =>
      simp only [List.flatMap_cons,List.length_append,ih]
      simp [sum,block]
  · clear total bd
    induction ids with
    | nil => simp
    | cons a l ih =>
      obtain ⟨na,nl⟩ := List.nodup_cons.mp nd
      rw [List.flatMap_cons,List.nodup_append]
      refine ⟨List.nodup_range',ih nl (fun i hi j hj =>
        dis i (by simp [hi]) j (by simp [hj])),?_⟩
      intro i hi j hj eq
      subst j
      obtain ⟨b,hb,v⟩ := List.mem_flatMap.mp hj
      have ne : a≠b := by intro e;subst b;contradiction
      exact noOverlap (dis a (by simp) b (by simp [hb]) ne) hi v

def Fills (ids : List Nat) (s : Nat → Seg) (n : Nat) (f : Nat → Nat) :=
  (∀ i, i<n → f i ∈ ids) ∧ ∀ a ∈ ids, ∀ i, (i<n ∧ f i=a) ↔ i ∈ block (s a)

theorem reconstructColumn (h : Tiling ids s n) : ∃ f, Fills ids s n f := by
  classical
  have cover (i : Nat) : ∃ a, i<n → a∈ids ∧ i ∈ block (s a) := by
    by_cases e : i<n
    · obtain ⟨a,u,v⟩ := List.mem_flatMap.mp ((paved h).mem_iff.mpr (List.mem_range.mpr e))
      exact ⟨a,fun _ => ⟨u,v⟩⟩
    exact ⟨0,fun t => False.elim (e t)⟩
  let f (i : Nat) := Classical.choose (cover i)
  have p (i : Nat) (e : i<n) : f i ∈ ids ∧ i ∈ block (s (f i)) :=
    Classical.choose_spec (cover i) e
  refine ⟨f,fun i e => (p i e).1,?_⟩
  intro a ha i
  constructor
  · rintro ⟨e,rfl⟩;exact (p i e).2
  intro b
  have e := Nat.lt_of_lt_of_le (blockMem.mp b).2 (h.bound a ha)
  refine ⟨e,?_⟩
  by_cases eq : f i=a
  · exact eq
  exact False.elim (noOverlap (h.dis _ (p i e).1 _ ha eq) (p i e).2 b)

theorem realized {C : Column} (h : Fills ids s C.n C.g) {a : Nat} (ha : a∈ids) :
    Earlier (s a) (raw C a) := by
  have perm : (members C a).Perm (block (s a)) := by
    apply (List.perm_ext_iff_of_nodup (nd _ _ _) (List.nodup_range')).mpr
    intro i
    exact (mem C.n C.g a i).trans (h.2 a ha i)
  have w : width C a = (s a).w := perm.length_eq.trans List.length_range'
  have bound : last C a ≤ (s a).stop := by
    unfold last
    split
    · omega
    · next t =>
      have := (blockMem.mp (perm.mem_iff.mp (List.max_mem t))).2
      omega
  refine ⟨w,?_⟩
  change last C a - width C a ≤ (s a).x
  rw [w]
  unfold Seg.stop at bound
  omega
#print axioms realized
#print axioms reconstructColumn
end Cooling65.Packing
