import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Edge sets, connectivity and minimum costs

Each pair records a single purchase in either orientation. Connectivity
is undirected. Redundant edges and repeated orientations can be dropped.
-/

namespace LevelTrees.Upper
open Finset
open scoped Classical
noncomputable section

abbrev Edges (V : Type) := Finset (V × V)
abbrev Table (V : Type) := V → V → ℝ

variable {V : Type} {E F : Edges V} {x y z : V} {d : Table V} {A : Finset V}

structure Metric (d : Table V) : Prop where
  nn : ∀ x y, 0 ≤ d x y
  symm : ∀ x y, d x y = d y x
  diag : ∀ x, d x x = 0
  tri : ∀ x y z, d x z ≤ d x y + d y z

def length (d : Table V) (E : Edges V) : ℝ := ∑ e ∈ E, d e.1 e.2

def cap (d : Table V) (b : ℝ) : Table V := fun x y => min (d x y) b

theorem length_nn (hd : Metric d) (E : Edges V) : 0 ≤ length d E :=
  sum_nonneg fun _ _ => hd.nn _ _

theorem length_mono (hd : Metric d) (sub : E ⊆ F) : length d E ≤ length d F :=
  sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => hd.nn _ _

theorem length_union [DecidableEq V] (hd : Metric d) (E F : Edges V) :
    length d (E ∪ F) ≤ length d E + length d F := by
  have eq : length d (E ∪ F) + length d (E ∩ F) = length d E + length d F :=
    sum_union_inter
  linarith only [eq,length_nn hd (E ∩ F)]

theorem length_insert [DecidableEq V] (hd : Metric d) (E : Edges V) (x y : V) :
    length d (insert (x,y) E) ≤ length d E + d x y := by
  by_cases h : (x,y) ∈ E
  · rw [insert_eq_of_mem h]
    exact le_add_of_nonneg_right (hd.nn _ _)
  · simp [length,h,add_comm]

theorem Metric.capped {b : ℝ} (hd : Metric d) (hb : 0 ≤ b) : Metric (cap d b) where
  nn _ _ := le_min (hd.nn _ _) hb
  symm x y := by simp only [cap, hd.symm x y]
  diag x := by simp [cap, hd.diag, min_eq_left hb]
  tri x y z := by
    unfold cap
    have c : 0 ≤ min (d y z) b := le_min (hd.nn _ _) hb
    rcases le_total (d x y) b with l|l
    · rw [min_eq_left l]
      rcases le_total (d y z) b with r|r
      · rw [min_eq_left r]
        exact (min_le_left _ _).trans (hd.tri _ _ _)
      rw [min_eq_right r]
      exact (min_le_right _ _).trans (le_add_of_nonneg_left (hd.nn _ _))
    rw [min_eq_right l]
    exact (min_le_right _ _).trans (le_add_of_nonneg_right c)

def Joined (E : Edges V) (x y : V) : Prop :=
  ∀ P : V → Prop, (∀ e ∈ E, P e.1 ↔ P e.2) → (P x ↔ P y)

theorem Joined.refl (E : Edges V) (x : V) : Joined E x x :=
  fun _ _ => Iff.rfl

theorem Joined.symm (h : Joined E x y) : Joined E y x :=
  fun _ hp => (h _ hp).symm

theorem Joined.trans (p : Joined E x y) (q : Joined E y z) : Joined E x z :=
  fun _ hp => (p _ hp).trans (q _ hp)

theorem Joined.edge {e : V × V} (h : e ∈ E) : Joined E e.1 e.2 :=
  fun _ hp => hp _ h

theorem Joined.pair (h : (x,y) ∈ E) : Joined E x y := Joined.edge h

theorem Joined.of_map (h : Joined E x y) (map : ∀ e ∈ E, Joined F e.1 e.2) :
    Joined F x y := fun P hp => h P (fun _ he => map _ he P hp)

theorem Joined.mono (h : Joined E x y) (sub : E ⊆ F) : Joined F x y :=
  h.of_map fun _ he => Joined.edge (sub he)

theorem Joined.agree {I : Type} (h : Joined E x y) {f : V → I}
    (stable : ∀ e ∈ E, f e.1 = f e.2) : f x = f y :=
  (h (fun z => f x = f z) fun e he => by rw [stable e he]).mp rfl

structure Span (E : Edges V) (A : Finset V) : Prop where
  inside : ∀ e ∈ E, e.1 ∈ A ∧ e.2 ∈ A
  join : ∀ x ∈ A, ∀ y ∈ A, Joined E x y

def Serves (E demands : Edges V) : Prop := ∀ e ∈ demands, Joined E e.1 e.2

theorem Serves.mono {B : Edges V} (h : Serves E B) (sub : E ⊆ F) : Serves F B :=
  fun _ he => (h _ he).mono sub

theorem Joined.insert [DecidableEq V] (E : Edges V) (x y : V) :
    Joined (insert (x,y) E) x y := Joined.pair (mem_insert_self _ _)

/-- The root in each component is chosen at a maximum label. -/
structure Roots (E : Edges V) (r : V → ℝ) (f : V → V) : Prop where
  own : ∀ x, Joined E x (f x)
  stable : ∀ e ∈ E, f e.1 = f e.2
  high : ∀ x, r x ≤ r (f x)

theorem Roots.eq {f : V → V} {r : V → ℝ} (h : Roots E r f) :
    Joined E x y ↔ f x = f y := by
  refine ⟨fun j => j.agree h.stable, fun e => ?_⟩
  have a := h.own x
  rw [e] at a
  exact a.trans (h.own y).symm

theorem Roots.fix {f : V → V} {r : V → ℝ} (h : Roots E r f) (x : V) :
    f (f x) = f x := (h.eq.mp (h.own x)).symm

def Best {I : Type} (P : I → Prop) (v : I → ℝ) (a : ℝ) :=
  (∃ x, P x ∧ v x = a) ∧ ∀ x, P x → a ≤ v x

def minimum {I : Type} (P : I → Prop) (v : I → ℝ) :=
  if h : ∃ a, Best P v a then h.choose else 0

theorem minimum_best {I : Type} [Fintype I] {P : I → Prop} (v : I → ℝ) (fe : ∃ x, P x) :
    Best P v (minimum P v) := by
  obtain ⟨x,px⟩ := fe
  have ne : (univ.filter P).Nonempty := ⟨x,mem_filter.mpr ⟨mem_univ _,px⟩⟩
  obtain ⟨i,hi,best⟩ := (univ.filter P).exists_min_image v ne
  have hex : ∃ a, Best P v a := ⟨v i,
    ⟨i,(mem_filter.mp hi).2,rfl⟩,fun j hj => best j (mem_filter.mpr ⟨mem_univ _,hj⟩)⟩
  unfold minimum
  rw [dite_eq_left hex]
  exact hex.choose_spec

def opt (d : Table V) (B : Edges V) := minimum (fun E => Serves E B) (length d)

def mst (d : Table V) (A : Finset V) := minimum (fun E => Span E A) (length d)

variable [Fintype V]

def payment [DecidableEq V] (r : V → ℝ) (f : V → V) := ∑ i ∈ univ.image f, r i

def potential [DecidableEq V] (d : Table V) (r : V → ℝ) :=
  minimum (fun p : Edges V × (V → V) => Roots p.1 r p.2)
    (fun p => length d p.1 + payment r p.2)

def level (r : V → ℝ) (b : ℝ) := univ.filter fun x => b ≤ r x

def positive (r : V → ℝ) := univ.filter fun x => 0 < r x

def band (D : ℝ) (p i : ℕ) := D / (p : ℝ)^i

def estimate (d : Table V) (r : V → ℝ) (D : ℝ) (p : ℕ) :=
  D + ∑ i ∈ range p, (band D p i + mst (cap d (band D p i)) (level r (band D p (i+1))))

theorem opt_best (d : Table V) (B : Edges V) : Best (fun E => Serves E B) (length d) (opt d B) :=
  minimum_best _ ⟨B,fun _ he => Joined.edge he⟩

theorem mst_best (d : Table V) (A : Finset V) : Best (fun E => Span E A) (length d) (mst d A) :=
  minimum_best _ ⟨A ×ˢ A,fun _ he => mem_product.mp he,fun _ hx _ hy =>
    Joined.pair (mem_product.mpr ⟨hx,hy⟩)⟩

theorem potential_best [DecidableEq V] (d : Table V) (r : V → ℝ) :
    Best (fun p : Edges V × (V → V) => Roots p.1 r p.2) (fun p => length d p.1 + payment r p.2)
      (potential d r) := minimum_best _ ⟨(∅,id),fun _ => Joined.refl _ _,
        fun _ he => False.elim (notMem_empty _ he),fun _ => le_rfl⟩

end
end LevelTrees.Upper
