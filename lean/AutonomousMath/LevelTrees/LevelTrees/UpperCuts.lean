import LevelTrees.UpperBasic

/-! # Working inside one component and deleting a bridge -/

namespace LevelTrees.Upper
open Finset
open scoped Classical
noncomputable section

variable {V : Type} {d : Table V} {x y a b : V} {E : Edges V} {U A : Finset V}

def trim [DecidableEq V] (E : Edges V) (A : Finset V) : Edges V :=
  E.filter (fun e => e.1 ∈ A)

theorem trim_sub [DecidableEq V] (E : Edges V) (A : Finset V) : trim E A ⊆ E :=
  filter_subset _ _

theorem Joined.trimmed [DecidableEq V] (h : Joined E x y) (hx : x ∈ U) (hy : y ∈ U)
    (stable : ∀ e ∈ E, e.1 ∈ U ↔ e.2 ∈ U) : Joined (trim E U) x y := by
  intro P hp
  have p := h (fun z => z ∈ U ∧ P z) (by
    intro e he
    rw [← stable e he]
    by_cases mem : e.1 ∈ U
    · exact and_congr_right fun _ => hp _ (mem_filter.mpr ⟨he,mem⟩)
    simp [mem])
  simpa only [hx,hy,true_and] using p

theorem Joined.reach_iff (h : Joined E x y) (z : V) :
    Joined E z x ↔ Joined E z y :=
  ⟨fun j => j.trans h,fun j => j.trans h.symm⟩

theorem Span.trimmed [DecidableEq V] (h : Span E A) (sub : U ⊆ A)
    (stable : ∀ e ∈ E, e.1 ∈ U ↔ e.2 ∈ U) : Span (trim E U) U where
  inside e he := by
    obtain ⟨he,mem⟩ := mem_filter.mp he
    exact ⟨mem,(stable e he).mp mem⟩
  join x hx y hy := (h.join x (sub hx) y (sub hy)).trimmed hx hy stable

variable [DecidableEq V]

theorem Joined.erase_of_redundant {e : V × V} (h : Joined E x y)
    (alt : Joined (E.erase e) e.1 e.2) : Joined (E.erase e) x y := by
  apply h.of_map
  intro f hf
  by_cases eq : f = e
  · exact eq.symm ▸ alt
  exact Joined.edge (mem_erase.mpr ⟨eq,hf⟩)

theorem Span.erase_of_redundant {e : V × V} (h : Span E A)
    (alt : Joined (E.erase e) e.1 e.2) : Span (E.erase e) A :=
  ⟨fun _ he => h.inside _ (mem_erase.mp he).2,
    fun _ hx _ hy => (h.join _ hx _ hy).erase_of_redundant alt⟩

def side (A : Finset V) (E : Edges V) (a : V) :=
  A.filter (Joined E a)

omit [DecidableEq V] in
theorem side_mem : x ∈ side A E a ↔ x ∈ A ∧ Joined E a x := mem_filter

theorem Span.side_stable {e : V × V} (h : Span E A) (a : V) :
    ∀ f ∈ E.erase e,
      f.1 ∈ side A (E.erase e) a ↔ f.2 ∈ side A (E.erase e) a := by
  intro f hf
  obtain ⟨hu,hv⟩ := h.inside _ (mem_erase.mp hf).2
  simp only [side_mem,hu,hv,true_and]
  exact (Joined.edge hf).reach_iff _

theorem Span.side_span {e : V × V} (h : Span E A) (a : V) :
    Span (trim (E.erase e) (side A (E.erase e) a)) (side A (E.erase e) a) where
  inside f hf := by
    obtain ⟨ge,mem⟩ := mem_filter.mp hf
    exact ⟨mem,(h.side_stable _ _ ge).mp mem⟩
  join x hx y hy :=
    ((side_mem.mp hx).2.symm.trans (side_mem.mp hy).2).trimmed hx hy (h.side_stable a)

theorem Span.side_union {e : V × V} (h : Span E A) (he : e ∈ E) :
    A = side A (E.erase e) e.1 ∪ side A (E.erase e) e.2 := by
  let P (z : V) := Joined (E.erase e) e.1 z ∨ Joined (E.erase e) e.2 z
  have stable : ∀ f ∈ E, P f.1 ↔ P f.2 := by
    intro f hf
    by_cases eq : f = e
    · subst f
      exact iff_of_true (.inl (Joined.refl _ _)) (.inr (Joined.refl _ _))
    have j : Joined (E.erase e) f.1 f.2 := Joined.edge (mem_erase.mpr ⟨eq,hf⟩)
    exact or_congr (j.reach_iff _) (j.reach_iff _)
  ext z
  simp only [mem_union,side_mem,← and_or_left]
  exact ⟨fun hz => ⟨hz,(h.join _ (h.inside _ he).1 _ hz P stable).mp
    (.inl (Joined.refl _ _))⟩,And.left⟩

theorem Span.side_lengths {e : V × V} (h : Span E A) (he : e ∈ E)
    (sep : ¬ Joined (E.erase e) e.1 e.2) (d : Table V) :
    length d (trim (E.erase e) (side A (E.erase e) e.1)) +
    length d (trim (E.erase e) (side A (E.erase e) e.2)) + d e.1 e.2 = length d E := by
  have dis : Disjoint (trim (E.erase e) (side A (E.erase e) e.1))
      (trim (E.erase e) (side A (E.erase e) e.2)) := by
    refine disjoint_left.mpr fun f h₁ h₂ => ?_
    exact sep ((side_mem.mp (mem_filter.mp h₁).2).2.trans
      (side_mem.mp (mem_filter.mp h₂).2).2.symm)
  have eq : trim (E.erase e) (side A (E.erase e) e.1) ∪
      trim (E.erase e) (side A (E.erase e) e.2) = E.erase e := by
    ext f
    unfold trim
    rw [mem_union,mem_filter,mem_filter,← and_or_left,← mem_union,← h.side_union he]
    exact ⟨And.left,fun hf => ⟨hf,(h.inside _ (mem_erase.mp hf).2).1⟩⟩
  unfold length
  rw [← sum_union dis,eq,add_comm,add_sum_erase _ (fun f => d f.1 f.2) he]

end
end LevelTrees.Upper
