import LevelTrees.UpperTour

/-! # Component maxima, lengths and demand labels -/

namespace LevelTrees.Upper
open Finset
open scoped Classical
noncomputable section

variable {V : Type} {d : Table V} {r : V → ℝ} {E B : Edges V} {f : V → V}

structure Labels (d : Table V) (B : Edges V) (r : V → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ r x
  bound : ∀ e ∈ B, d e.1 e.2 ≤ min (r e.1) (r e.2)
  tight : ∀ x, 0 < r x → ∃ y, ((x,y) ∈ B ∨ (y,x) ∈ B) ∧ d x y = r x

variable [DecidableEq V]

def incident (d : Table V) (B : Edges V) (x : V) : Finset ℝ :=
  (B.filter fun e => e.1 = x ∨ e.2 = x).image fun e => d e.1 e.2

def labels (d : Table V) (B : Edges V) (x : V) :=
  (insert 0 (incident d B x)).max' (insert_nonempty _ _)

theorem label_spec (hd : Metric d) (B : Edges V) : Labels d B (labels d B) where
  nonneg _ := le_max' _ _ (mem_insert_self _ _)
  bound e he := by
    apply le_min
    · exact le_max' _ _ (mem_insert_of_mem (mem_image_of_mem
        (fun p : V × V => d p.1 p.2) (mem_filter.mpr ⟨he,Or.inl rfl⟩)))
    · exact le_max' _ _ (mem_insert_of_mem (mem_image_of_mem
        (fun p : V × V => d p.1 p.2) (mem_filter.mpr ⟨he,Or.inr rfl⟩)))
  tight x pos := by
    have mem : labels d B x ∈ incident d B x :=
      mem_of_mem_insert_of_ne (max'_mem _ _) (ne_of_gt pos)
    obtain ⟨⟨a,b⟩,he,eq⟩ := mem_image.mp mem
    obtain ⟨h,e⟩ := mem_filter.mp he
    change a = x ∨ b = x at e
    rcases e with rfl|rfl
    · exact ⟨b,.inl h,eq⟩
    exact ⟨a,.inr h,(hd.symm _ _).trans eq⟩

variable [Fintype V]

omit [DecidableEq V] in
theorem roots_exist (E : Edges V) (r : V → ℝ) : ∃ f, Roots E r f := by
  let S (x) := univ.filter (Joined E x)
  have mem (x) : x ∈ S x := mem_filter.mpr ⟨mem_univ _,Joined.refl _ _⟩
  have ne (x) : (S x).Nonempty := ⟨x,mem x⟩
  let choose (A : Finset V) (h : A.Nonempty) := (A.exists_max_image r h).choose
  refine ⟨fun x => choose (S x) (ne x),?_,?_,?_⟩
  · intro x
    exact (mem_filter.mp ((S x).exists_max_image r (ne x)).choose_spec.1).2
  · intro e he
    have eq : S e.1 = S e.2 := by
      ext x
      simp only [S,mem_filter,mem_univ,true_and]
      have t := Joined.edge he
      exact ⟨t.symm.trans,t.trans⟩
    have aux {A B : Finset V} (e : A = B) (ha : A.Nonempty) (hb : B.Nonempty) :
        choose A ha = choose B hb := by subst B; rfl
    exact aux eq (ne _) (ne _)
  · intro x
    exact ((S x).exists_max_image r (ne x)).choose_spec.2 _ (mem x)

def group (f : V → V) (i : V) := univ.filter fun x => f x = i

theorem in_group {x i : V} : x ∈ group f i ↔ f x = i := by simp [group]

theorem Roots.mem (a : Roots E r f) {i : V} (hi : i ∈ univ.image f) : i ∈ group f i := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp hi
  exact in_group.mpr (a.fix x)

theorem Roots.span (a : Roots E r f) (i : V) : Span (trim E (group f i)) (group f i) := by
  have st (e) (he : e ∈ E) : e.1 ∈ group f i ↔ e.2 ∈ group f i := by
    rw [in_group,in_group,a.stable _ he]
  refine ⟨fun e he => ?_,fun x hx y hy => ?_⟩
  · obtain ⟨he,hx⟩ := mem_filter.mp he
    exact ⟨hx,(st _ he).mp hx⟩
  · exact (a.eq.mpr ((in_group.mp hx).trans (in_group.mp hy).symm)).trimmed hx hy st

def part (d : Table V) (E : Edges V) (f : V → V) (i : V) :=
  length d (trim E (group f i))

theorem parts_length (d : Table V) (E : Edges V) (f : V → V) :
    ∑ i ∈ univ.image f, part d E f i = length d E := by
  simp only [part,length,trim,sum_filter,in_group]
  rw [sum_comm]
  exact sum_congr rfl fun e _ => by simp [mem_image_of_mem f (mem_univ e.1)]

theorem Labels.partner (hd : Metric d) (lab : Labels d B r) (serve : Serves E B)
    (a : Roots E r f) {i : V} (hi : i ∈ univ.image f) :
    ∃ j ∈ group f i, d i j = r i := by
  rcases (lab.nonneg i).eq_or_lt with z|pos
  · exact ⟨i,a.mem hi,(hd.diag _).trans z⟩
  obtain ⟨j,h,eq⟩ := lab.tight _ pos
  have join : Joined E j i := by
    rcases h with h|h
    · exact (serve _ h).symm
    · exact serve _ h
  exact ⟨j,in_group.mpr ((a.eq.mp join).trans (in_group.mp (a.mem hi))),eq⟩

theorem Labels.part_le (hd : Metric d) (lab : Labels d B r) (serve : Serves E B)
    (a : Roots E r f) {i : V} (hi : i ∈ univ.image f) : r i ≤ part d E f i := by
  obtain ⟨j,hj,eq⟩ := lab.partner hd serve a hi
  exact eq.symm.trans_le ((a.span i).distance hd (a.mem hi) hj)

theorem Labels.pay_le (hd : Metric d) (lab : Labels d B r) (serve : Serves E B)
    (a : Roots E r f) : payment r f ≤ length d E := by
  rw [← parts_length d E f]
  exact sum_le_sum fun _ hi => lab.part_le hd serve a hi

theorem potential_le_twice (hd : Metric d) (lab : Labels d B r) :
    potential d r ≤ 2 * opt d B := by
  obtain ⟨E,hE,eq⟩ := (opt_best d B).1
  obtain ⟨f,a⟩ := roots_exist E r
  have bound : potential d r ≤ length d E + payment r f := (potential_best d r).2 (E,f) a
  linarith only [lab.pay_le hd hE a,bound,eq]

end
end LevelTrees.Upper
