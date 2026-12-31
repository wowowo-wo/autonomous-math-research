import Mathlib.Logic.Equiv.Fintype

/-! Cubic graphs with three consistently colored incident edges.
In the Hamiltonian construction the cycle alternates two colors and the
matching supplies the third. Words are stored in reverse traversal order. -/

namespace RootedBallCounts
abbrev Color := Fin 3

structure Core (A : Type) where
  next : A → Color → A
  back : ∀ a c, next (next a c) c = a
  moves : ∀ a c, next a c ≠ a
  separate : ∀ a, Function.Injective (next a)

namespace Core
variable {A : Type} (P Q : Core A) {t : ℕ}

def read (a : A) : List Color → A
  | [] => a
  | c :: w => P.next (read a w) c

def Reduced : List Color → Prop
  | [] => True
  | c :: w => w.head? ≠ some c ∧ Reduced w

/-- A short-cycle obstruction in terms of nonbacktracking words.
Two distinct such words of length ≤ t ending at the same vertex would
give a cycle of length at most 2t. -/
def Free (P : Core A) (t : ℕ) : Prop :=
  ∀ a u v, Reduced u → Reduced v → u.length ≤ t → v.length ≤ t →
    P.read a u = P.read a v → u = v

def popPush (c : Color) (w : List Color) : List Color :=
  if w.head? = some c then w.tail else c :: w

theorem read_popPush (a : A) (w : List Color) (c : Color) :
    P.read a (popPush c w) = P.next (P.read a w) c := by
  unfold popPush
  split
  · rename_i e
    cases w with
    | nil => contradiction
    | cons b w =>
      have h : b = c := Option.some.inj e
      subst b
      exact (P.back _ _).symm
  · rfl

theorem reduced_popPush (c : Color) {w : List Color} (h : Reduced w) :
    Reduced (popPush c w) := by
  unfold popPush
  split
  · cases w with
    | nil => trivial
    | cons b w => exact h.2
  · exact ⟨by assumption,h⟩

theorem popPush_length (c : Color) (w : List Color) : (popPush c w).length ≤ w.length + 1 := by
  unfold popPush
  split <;> simp
  omega

/-- A permutation agreeing with the two colored tree developments
through depth t. Its action elsewhere has no constraints. -/
def Chart (P Q : Core A) (a b : A) (t : ℕ) (e : Equiv.Perm A) : Prop :=
  ∀ w, Reduced w → w.length ≤ t → e (P.read a w) = Q.read b w

theorem chart_exists [Finite A] (hp : P.Free t) (hq : Q.Free t) (a b : A) :
    ∃ e, Chart P Q a b t e := by
  let W := {w : List Color // Reduced w ∧ w.length ≤ t}
  let f (G : Core A) (x : A) := fun w : W => G.read x w.val
  have hinj (G : Core A) (x : A) (h : G.Free t) : Function.Injective (f G x) :=
    fun u v he => Subtype.ext (h x u.val v.val u.property.1 v.property.1
      u.property.2 v.property.2 he)
  have : Finite W := Finite.of_injective _ (hinj P a hp)
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair _ _ (hinj P a hp) (hinj Q b hq)
  exact ⟨e,fun w hr hl => he ⟨w,hr,hl⟩⟩

variable {P Q} {a b : A} {e : Equiv.Perm A}

theorem Chart.symm (h : Chart P Q a b t e) : Chart Q P b a t e.symm :=
  fun w hr hl => (e.symm_apply_eq).mpr (h w hr hl).symm

theorem Chart.center (h : Chart P Q a b t e) : e a = b := h [] trivial (Nat.zero_le _)

theorem Chart.color (h : Chart P Q a b t e) {w : List Color}
    (hr : Reduced w) (hl : w.length < t) (c : Color) :
    e (P.next (P.read a w) c) = Q.next (e (P.read a w)) c := by
  have hx := h _ (reduced_popPush c hr) ((popPush_length c w).trans hl)
  rw [read_popPush, read_popPush] at hx
  rw [h w hr hl.le]
  exact hx

end Core
end RootedBallCounts
