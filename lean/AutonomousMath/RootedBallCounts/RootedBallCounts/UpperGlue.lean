import RootedBallCounts.UpperEncoding
import Mathlib.Data.Fintype.Sigma

/-! Gluing two numbered child graphs along a separator. -/
namespace RootedBallCounts.Glue
open Finset Encoding
noncomputable section
open scoped Classical

variable {A B V : Type*} {G : V → V → Prop} {L : A → A → Prop} {R : B → B → Prop}

def sameSide (L : A → A → Prop) (R : B → B → Prop) : A ⊕ B → A ⊕ B → Prop
  | .inl a, .inl b => L a b
  | .inr a, .inr b => R a b
  | _, _ => False

/-- The graphs on the children cover all vertices and edges. -/
structure Join (G : V → V → Prop) (L : A → A → Prop) (R : B → B → Prop) where
  map : A ⊕ B → V
  onto : Function.Surjective map
  left : Function.Injective (fun a => map (.inl a))
  right : Function.Injective (fun b => map (.inr b))
  union : ∀ x y, G x y ↔ ∃ a b, map a = x ∧ map b = y ∧ sameSide L R a b

namespace Join
variable [Fintype A] [Fintype B]
variable (j : Join G L R)

def overlap : Finset (A × B) := univ.filter fun p => j.map (.inl p.1) = j.map (.inr p.2)

theorem cross (a b) : (a,b) ∈ j.overlap ↔ j.map (.inl a) = j.map (.inr b) := by
  simp [overlap]

variable {F : V → V → Prop} (t : Join F L R)

theorem kernel (eq : j.overlap = t.overlap) (a b) :
    j.map a = j.map b ↔ t.map a = t.map b := by
  cases a <;> cases b
  · exact ⟨fun h => congrArg _ (congrArg Sum.inl (j.left h)),
      fun h => congrArg _ (congrArg Sum.inl (t.left h))⟩
  · rw [← cross, eq, cross]
  · rw [eq_comm, ← cross, eq, cross, eq_comm]
  · exact ⟨fun h => congrArg _ (congrArg Sum.inr (j.right h)),
      fun h => congrArg _ (congrArg Sum.inr (t.right h))⟩

theorem unique (eq : j.overlap = t.overlap) :
    ∃ f : V ≃ V, ∀ x y, G x y ↔ F (f x) (f y) := by
  choose rep hrep using j.onto
  let u := fun x => t.map (rep x)
  have hu (a) : u (j.map a) = t.map a := (j.kernel t eq _ _).mp (hrep _)
  have inj : Function.Injective u := by
    intro x y h
    have e := (j.kernel t eq (rep x) (rep y)).mpr h
    rwa [hrep,hrep] at e
  have surj : Function.Surjective u := by
    intro y
    obtain ⟨a,rfl⟩ := t.onto y
    exact ⟨_,hu a⟩
  refine ⟨Equiv.ofBijective u ⟨inj,surj⟩,fun x y => ?_⟩
  change G x y ↔ F (u x) (u y)
  rw [j.union,t.union]
  constructor
  · rintro ⟨a,b,rfl,rfl,h⟩
    exact ⟨a,b,(hu a).symm,(hu b).symm,h⟩
  · rintro ⟨a,b,ha,hb,h⟩
    exact ⟨a,b,inj ((hu a).trans ha),inj ((hu b).trans hb),h⟩

end Join

variable {T : ℕ → Type*} [∀ n, Fintype (T n)]
variable (E : ∀ n, T n → Fin n → Fin n → Prop)
variable {n k : ℕ}

/-- Possible child sizes. Bounds allow overlap and exclude very small
children once above the separator threshold. -/
def Feasible (n k : ℕ) (p : Fin (n+1) × Fin (n+1)) : Prop :=
  2 ≤ p.1.val ∧ 2 ≤ p.2.val ∧ 4*p.1.val ≤ 3*n ∧ 4*p.2.val ≤ 3*n ∧
  n ≤ p.1.val + p.2.val ∧ p.1.val + p.2.val ≤ n+k

abbrev Sizes (n k : ℕ) := {p // Feasible n k p}

abbrev Data (T : ℕ → Type*) (n k : ℕ) (p : Sizes n k) :=
  T p.val.1.val × T p.val.2.val ×
    (Fin k → Option (Fin p.val.1.val × Fin p.val.2.val))

def split (n k : ℕ) (i : T n) : Prop :=
  ∃ (p : Sizes n k) (l : T p.val.1.val) (r : T p.val.2.val)
    (j : Join (E n i) (E _ l) (E _ r)), j.overlap.card ≤ k

def describes (i : T n) (p : Sizes n k) (d : Data T n k p) :=
  ∃ j : Join (E n i) (E _ d.1) (E _ d.2.1), ∀ x, reports some d.2.2 x ↔ x ∈ j.overlap

omit [∀ n, Fintype (T n)] in
theorem store (i : T n) (h : split E n k i) :
    ∃ w : Σ p : Sizes n k, Data T n k p, describes E i w.1 w.2 := by
  obtain ⟨p,l,r,j,hj⟩ := h
  obtain ⟨u,hu⟩ := pack some j.overlap hj (fun x _ => ⟨x,rfl⟩)
  exact ⟨⟨p,l,r,u⟩,j,hu⟩

omit [∀ n, Fintype (T n)] in
theorem decode (i i' : T n) (p : Sizes n k) (d : Data T n k p)
    (a : describes E i p d) (b : describes E i' p d) :
    ∃ f : Fin n ≃ Fin n, ∀ x y, E n i x y ↔ E n i' (f x) (f y) := by
  obtain ⟨j,hj⟩ := a
  obtain ⟨t,ht⟩ := b
  exact j.unique t (Finset.ext fun x => (hj x).symm.trans (ht x))

theorem cardinal
    (sep : ∀ i i' : T n, (∃ f : Fin n ≃ Fin n,
      ∀ x y, E n i x y ↔ E n i' (f x) (f y)) → i = i')
    (sp : ∀ i, split E n k i) :
    Fintype.card (T n) ≤ ∑ p : Sizes n k, Fintype.card (Data T n k p) := by
  choose w hw using fun i => store E i (sp i)
  have inj : Function.Injective w := by
    intro i j eq
    have hi := hw i
    rw [eq] at hi
    exact sep i j (decode E _ _ _ _ hi (hw j))
  rw [← Fintype.card_sigma]
  exact Fintype.card_le_of_injective w inj

end
end RootedBallCounts.Glue
