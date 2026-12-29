import LevelTrees.ClosureMST

/-! # Uniqueness of a named weighted spanning tree

A tree is a spanning set in which each edge is the sole crossing of
some cut. Purchases have ordered endpoints. Equality of the named
edges forgets orientations and ignores loops of zero cost.
-/

namespace LevelTrees
open Upper Finset
open scoped Classical
noncomputable section

variable {V E : Type} {d d' : Table V} {A : Finset V} {T U : Edges V}

def Named (T : Edges V) (x y : V) : Prop := (x,y) ∈ T ∨ (y,x) ∈ T

structure IsTree (T : Edges V) (A : Finset V) : Prop extends Span T A where
  cuts : ∀ e ∈ T, ∃ c : V → Bool, c e.1 ≠ c e.2 ∧
    ∀ j ∈ T, c j.1 ≠ c j.2 → e = j

def Same [Fintype V] (d d' : Table V) (A : Finset V) : Prop :=
  ∃ T : Edges V, IsTree T A ∧ length d T = mst d A ∧ length d' T = mst d' A ∧
    (∀ e ∈ T, d e.1 e.2 = d' e.1 e.2) ∧
    ∀ U : Edges V, Span U A → (length d U = mst d A ∨ length d' U = mst d' A) →
      ∀ x y, x ≠ y → (Named U x y ↔ Named T x y)

theorem IsTree.ne (tree : IsTree T A) {e : V × V} (h : e ∈ T) : e.1 ≠ e.2 := by
  obtain ⟨c,p,_⟩ := tree.cuts e h
  exact fun q => p (congrArg c q)

theorem IsTree.length_le (tree : IsTree T A) (hd : IsMetric d)
    (sub : ∀ e ∈ T, Named U e.1 e.2) : length d T ≤ length d U := by
  let f (e : V × V) := if e ∈ U then e else e.swap
  have incl : T.image f ⊆ U := by
    intro j hj
    obtain ⟨e,he,rfl⟩ := mem_image.mp hj
    by_cases h : e ∈ U
    · simp [f,h]
    rw [show f e = e.swap from ite_eq_right h]
    exact (sub e he).resolve_left h
  have inj : Set.InjOn f ↑T := by
    intro e he j hj eq
    obtain ⟨c,p,uniq⟩ := tree.cuts e he
    have cut (a : V × V) : c (f a).1 ≠ c (f a).2 ↔ c a.1 ≠ c a.2 := by
      unfold f
      split
      · exact Iff.rfl
      exact ne_comm
    apply uniq j hj
    rw [← cut j,← eq,cut]
    exact p
  have eq : length d (T.image f) = length d T := by
    rw [length,sum_image inj]
    refine sum_congr rfl fun e _ => ?_
    unfold f
    split
    · rfl
    exact hd.symm _ _
  exact eq.ge.trans (length_mono hd.upper incl)

variable [Fintype V]

/-- When a minimizer contains all the edges of a spanning tree, no
additional nonloop edge can occur in it. -/
theorem IsTree.unique (tree : IsTree T A) (hd : IsMetric d)
    (hs : Span U A) (best : length d U = mst d A)
    (sub : ∀ e ∈ T, Named U e.1 e.2) :
    ∀ x y, x ≠ y → (Named U x y ↔ Named T x y) := by
  have necessary (u v : V) (ne : u ≠ v) (hu : (u,v) ∈ U) : Named T u v := by
    by_contra h
    have conn : Span (U.erase (u,v)) A := by
      refine ⟨fun e he => hs.inside e (mem_erase.mp he).2, ?_⟩
      intro x hx y hy
      refine (tree.join x hx y hy).of_map fun e he => ?_
      rcases sub e he with p|p
      · refine Joined.edge (mem_erase.mpr ⟨?_,p⟩)
        exact fun eq => h (.inl (eq ▸ he))
      · refine (Joined.pair (mem_erase.mpr ⟨?_,p⟩)).symm
        intro eq
        have e' : e = (v,u) := by
          obtain ⟨e₁,e₂⟩ := e
          exact Prod.ext (congrArg Prod.snd eq) (congrArg Prod.fst eq)
        exact h (.inr (e' ▸ he))
    have drop : length d (U.erase (u,v)) + d u v = length d U :=
      sum_erase_add U (fun e => d e.1 e.2) hu
    linarith only [drop, best, (mst_best d A).2 _ conn, hd.pos ne]
  intro x y ne
  constructor
  · rintro (p|p)
    · exact necessary x y ne p
    exact Or.symm (necessary y x (Ne.symm ne) p)
  rintro (p|p)
  · exact sub (x,y) p
  exact Or.symm (sub (y,x) p)

/-- A useful sufficient condition for a common observation. -/
theorem same_of_forced (hd : IsMetric d) (hd' : IsMetric d') (tree : IsTree T A)
    (agree : ∀ e ∈ T, d e.1 e.2 = d' e.1 e.2)
    (req : ∀ U : Edges V, Span U A → (length d U = mst d A ∨ length d' U = mst d' A) →
      ∀ e ∈ T, Named U e.1 e.2) : Same d d' A := by
  refine ⟨T,tree,?_,?_,agree,?_⟩
  · obtain ⟨U,hU,eq⟩ := (mst_best d A).1
    exact le_antisymm ((tree.length_le hd (req U hU (.inl eq))).trans_eq eq)
      ((mst_best d A).2 _ tree.toSpan)
  · obtain ⟨U,hU,eq⟩ := (mst_best d' A).1
    exact le_antisymm ((tree.length_le hd' (req U hU (.inr eq))).trans_eq eq)
      ((mst_best d' A).2 _ tree.toSpan)
  intro U hU h
  have sub := req U hU h
  rcases h with e|e
  · exact tree.unique hd hU e sub
  exact tree.unique hd' hU e sub

namespace Net
variable (N : Net V E) [Fintype E]

def tree : Edges V := univ.image fun i => (N.l i,N.r i)

omit [Fintype V] in
theorem tree_mem (i : E) : (N.l i,N.r i) ∈ N.tree :=
  mem_image_of_mem (fun i => (N.l i,N.r i)) (mem_univ i)

theorem isTree : IsTree N.tree univ where
  inside e _ := ⟨mem_univ _,mem_univ _⟩
  join x _ y _ := by
    intro P h
    exact decide_eq_decide.mp (N.span (fun v => decide (P v))
      (fun i => decide_eq_decide.mpr (h _ (N.tree_mem i))) x y)
  cuts e he := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    refine ⟨N.c i,N.basis_ne i,?_⟩
    intro j hj h
    obtain ⟨k,_,rfl⟩ := mem_image.mp hj
    rw [(N.basis i k).mp h]

theorem same : Same N.cheap N.full univ := by
  refine same_of_forced N.cheap_metric N.full_metric N.isTree ?_ ?_
  · intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact (N.cheap_edge i).trans (N.full_edge i).symm
  intro U hU best e he
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  rcases best with h|h
  · refine forced N.cheap_metric hU h (mem_univ (N.l i)) (mem_univ (N.r i))
      (N.c i) (N.basis_ne i) ?_
    intro u _ v _ c a b
    rw [N.cheap_edge]
    exact N.cheap_strict i c a b
  refine forced N.full_metric hU h (mem_univ (N.l i)) (mem_univ (N.r i))
    (N.c i) (N.basis_ne i) ?_
  intro u _ v _ c a b
  rw [N.full_edge]
  exact N.full_strict i c a b

end Net
end
end LevelTrees
