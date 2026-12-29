import CompletionSets.PatternCycle
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Max

/-! # The greatest transfer from a safe system of bounds

Use only upper arcs in the path distance. A single lower arc closes
each of those paths into a signed cycle, giving the required lower
bound even if the path infimum is not attained.
-/

namespace CompletionSets.Pattern
noncomputable section
open scoped Classical
open Finset

variable {X : Type*} {P : Spec X} {A B : Data P} {d e : Table X} {x y z : X}
  {k n r : ℕ} {a u : ℝ}

namespace Distance

def Safe (B : Data P) (d : Table X) : Prop :=
  ∀ {x : X} {k n r : ℕ} {a u : ℝ}, Route B d x x k n a u r → n ≤ 1 → 0 ≤ a

def costs (B : Data P) (d : Table X) (x y : X) : Set ℝ :=
  {a | ∃ k u r, Route B d x y k 0 a u r}

def graph (B : Data P) (d : Table X) (x y : X) := sInf (costs B d x y)

private theorem arc_min (g : Satisfies P B e) (edge : Arc B d x y n a u r) (hn : n = 0) :
    min (d x y) (e x y) ≤ a := by
  cases edge with
  | up ne h => exact (min_le_right _ _).trans (g.2 x y ne h).2
  | cap => exact (min_le_left _ _).trans (le_add_of_nonneg_right (P.bn x y))
  | lo | floor => contradiction

private theorem nonneg (hd : Strict d) (g : Satisfies P B e)
    (w : Route B d x y k n a u r) (hn : n = 0) : 0 ≤ a := by
  induction w with
  | nil => exact le_rfl
  | cons h _ ih =>
    have low := arc_min g h (by omega)
    exact add_nonneg ((le_min (hd.nn _ _) (g.1.nn _ _)).trans low) (ih (by omega))

private theorem first (hd : Strict d) (g : Satisfies P B e)
    (w : Route B d x y k n a u r) (hn : n = 0) (ne : x ≠ y) :
    ∃ z, x ≠ z ∧ min (d x z) (e x z) ≤ a := by
  cases w with
  | nil => contradiction
  | cons h t =>
    exact ⟨_,h.ne,(arc_min g h (by omega)).trans
      (le_add_of_nonneg_right (nonneg hd g t (by omega)))⟩

private theorem exists_cost (B : Data P) (d : Table X) (x y : X) :
    (costs B d x y).Nonempty := by
  by_cases ne : x = y
  · subst y
    exact ⟨_,_,_,_,.nil _⟩
  by_cases exactEdge : P.H x y
  · exact ⟨_,_,_,_,(Arc.up ne (P.sub _ _ exactEdge)).single⟩
  exact ⟨_,_,_,_,(Arc.cap ne exactEdge).single⟩

theorem lower {b : ℝ}
    (h : ∀ {k : ℕ} {a u : ℝ} {r : ℕ}, Route B d x y k 0 a u r → b ≤ a) :
    b ≤ graph B d x y := by
  refine le_csInf (exists_cost B d x y) ?_
  rintro _ ⟨_,_,_,w⟩
  exact h w

theorem upper (hd : Strict d) (g : Satisfies P B e) (w : Route B d x y k 0 a u r) :
    graph B d x y ≤ a := by
  refine csInf_le ⟨0,?_⟩ ⟨k,u,r,w⟩
  rintro _ ⟨_,_,_,t⟩
  exact nonneg hd g t rfl

private theorem swap (hd : Strict d) (g : Satisfies P B e) (x y : X) :
    graph B d x y ≤ graph B d y x :=
  lower fun w => upper hd g (w.reverse hd)

theorem pseudo (hd : Strict d) (g : Satisfies P B e) : Pseudo (graph B d) where
  nn _ _ := lower fun w => nonneg hd g w rfl
  diag x := le_antisymm (upper hd g (.nil x)) (lower fun w => nonneg hd g w rfl)
  symm x y := le_antisymm (swap hd g x y) (swap hd g y x)
  tri x y z := by
    apply sub_le_iff_le_add.mp
    refine lower ?_
    intro _ _ _ _ w
    rw [sub_le_iff_le_add]
    apply sub_le_iff_le_add'.mp
    exact lower fun t => sub_le_iff_le_add'.mpr (upper hd g (w.append t))

theorem strict [Finite X] (hd : Strict d) (g : Satisfies P B e) : Strict (graph B d) := by
  let _ := Fintype.ofFinite X
  refine ⟨pseudo hd g,?_⟩
  intro x y ne
  have many : (univ.erase x).Nonempty := ⟨y,mem_erase.mpr ⟨ne.symm,mem_univ _⟩⟩
  obtain ⟨z,hz,best⟩ := (univ.erase x).exists_min_image (fun i => min (d x i) (e x i)) many
  have xz := (mem_erase.mp hz).1.symm
  refine (lt_min (hd.pos xz) (g.1.pos xz)).trans_le (lower ?_)
  intro k a u r w
  obtain ⟨i,hi,le⟩ := first hd g w rfl ne
  exact (best i (mem_erase.mpr ⟨hi.symm,mem_univ _⟩)).trans le

theorem satisfies (hd : Strict d) (g : Satisfies P B e) (safe : Safe B d)
    (pos : Strict (graph B d)) : Satisfies P B (graph B d) := by
  refine ⟨pos,?_⟩
  intro x y ne h
  refine ⟨lower ?_,upper hd g (Arc.up ne h).single⟩
  intro k a u r w
  have ok := safe (.cons (.lo ne h) (w.reverse hd)) (by decide)
  linarith only [ok]

theorem within (h : Criterion P) (c : Changed P A B)
    (f : Satisfies P A d) (g : Satisfies P B e) (safe : Safe B d)
    (q : Satisfies P B (graph B d)) : Within P.b d (graph B d) := by
  intro x y
  by_cases eq : x = y
  · subst y
    simp only [f.1.diag,q.1.diag,zero_add,and_self]
    exact P.bn x x
  by_cases ex : P.H x y
  · have obs := P.sub x y ex
    obtain ⟨dl,du⟩ := f.2 x y eq obs
    obtain ⟨ql,qu⟩ := q.2 x y eq obs
    obtain ⟨l,_,_,u⟩ := c x y eq obs
    have price := h.edge x y eq obs
    constructor <;> linarith only [dl,du,ql,qu,l,u,price,A.exact_on x y eq ex]
  refine ⟨sub_le_iff_le_add.mp (lower ?_),upper f.1 g (Arc.cap eq ex).single⟩
  intro k a u r w
  have ok := safe (.cons (.floor eq ex) (w.reverse f.1)) (by decide)
  linarith only [ok]

theorem transfer (h : Criterion P) (c : Changed P A B)
    (f : Satisfies P A d) (g : Satisfies P B e) (safe : Safe B d)
    (pos : Strict (graph B d)) :
    Satisfies P B (graph B d) ∧ Within P.b d (graph B d) := by
  have q := satisfies f.1 g safe pos
  exact ⟨q,within h c f g safe q⟩

theorem greatest {p : Table X} (f : Satisfies P B p) (h : Within P.b d p) (x y : X) :
    p x y ≤ graph B d x y := by
  have edge {x y : X} {n : ℕ} {a u : ℝ} {r : ℕ}
      (w : Arc B d x y n a u r) (hn : n = 0) : p x y ≤ a := by
    cases w with
    | up ne obs => exact (f.2 x y ne obs).2
    | cap => exact (h x y).2
    | lo | floor => contradiction
  have bound {x y : X} {k n : ℕ} {a u : ℝ} {r : ℕ}
      (w : Route B d x y k n a u r) (hn : n = 0) : p x y ≤ a := by
    induction w with
    | nil => exact (f.1.diag _).le
    | cons e _ ih =>
      exact (f.1.tri _ _ _).trans
        (add_le_add (edge e (by omega)) (ih (by omega)))
  exact lower fun w => bound w rfl

end Distance

theorem sufficient_of_safe [Finite X] (h : Criterion P)
    (safe : ∀ {A B : Data P} {d e : Table X}, Changed P A B →
      Satisfies P A d → Satisfies P B e → Distance.Safe B d) : Works P := by
  intro A B d e c f g
  exact ⟨_,Distance.transfer h c f g (safe c f g) (Distance.strict f.1 g)⟩

theorem cycle_safe (h : Criterion P) (c : Changed P A B)
    (f : Satisfies P A d) (g : Satisfies P B e) : Distance.Safe B d :=
  fun w hn => cycle h c f g w hn

theorem sufficient [Finite X] (h : Criterion P) : Works P :=
  sufficient_of_safe h (fun c f g => cycle_safe h c f g)

end
end CompletionSets.Pattern
