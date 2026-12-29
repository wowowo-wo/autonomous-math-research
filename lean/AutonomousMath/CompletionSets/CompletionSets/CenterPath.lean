import CompletionSets.Envelope
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # Uniform approximation of every completion

A center must lie above the upper envelope minus the radius and
below the lower envelope plus the radius. We take path infima for
the latter bound. Neither endpoint attainment at the lower envelope
nor finiteness of the ground set is required.
-/

namespace CompletionSets
noncomputable section
open scoped Classical
variable {X : Type*} {L U p : Table X} {r : ℝ}

structure Center (L U : Table X) (r : ℝ) (p : Table X) : Prop where
  nonneg : 0 ≤ r
  strict : Strict p
  near : ∀ d, Fits L U d → Within (fun _ _ => r) p d

namespace Center

theorem bounds (B : Sharp L U) (h : Center L U r p) (x y : X) :
    U x y ≤ p x y + r ∧ p x y ≤ L x y + r := by
  refine ⟨(h.near U B.top x y).2,sub_le_iff_le_add.mp ?_⟩
  exact B.low x y _ fun d hd => sub_le_iff_le_add.mpr (h.near d hd x y).1

theorem of_bounds (hr : 0 ≤ r) (hp : Strict p)
    (b : ∀ x y, U x y ≤ p x y + r ∧ p x y ≤ L x y + r) : Center L U r p := by
  refine ⟨hr,hp,?_⟩
  intro d hd x y
  exact ⟨(b x y).2.trans (add_le_add_left (hd.2 x y).1 _),
    (hd.2 x y).2.trans (b x y).1⟩

/-- A walk uses k edges and has total lower weight a. -/
inductive Walk (L : Table X) : X → X → ℕ → ℝ → Prop
  | nil (x : X) : Walk L x x 0 0
  | cons (x : X) {y z : X} {k : ℕ} {a : ℝ} :
      Walk L y z k a → Walk L x z (k+1) (L x y + a)

variable {x y z : X} {k j : ℕ} {a b : ℝ}

theorem Walk.edge (L : Table X) (x y : X) : Walk L x y 1 (L x y) := by
  simpa only [add_zero] using Walk.cons x (Walk.nil (L := L) y)

theorem Walk.append (h : Walk L x y k a) (g : Walk L y z j b) :
    Walk L x z (k+j) (a+b) := by
  induction h with
  | nil => simpa only [zero_add] using g
  | @cons x y w n c _ ih =>
    rw [Nat.succ_add,add_assoc]
    exact Walk.cons x (ih g)

theorem Walk.reverse (h : Walk L x y k a) (B : Sharp L U) : Walk L y x k a := by
  induction h with
  | nil => exact .nil _
  | @cons x y z k a _ ih =>
    rw [B.symm x y, add_comm (L y x)]
    exact ih.append (.edge _ _ _)

theorem Walk.nonneg (h : Walk L x y k a) (B : Sharp L U) : 0 ≤ a := by
  induction h with
  | nil => exact le_rfl
  | cons _ _ ih => exact add_nonneg (B.nonneg _ _) ih

theorem Walk.bound (h : Walk L x y k a) (hp : Pseudo p)
    (step : ∀ i j, p i j ≤ L i j + r) : p x y ≤ a + k*r := by
  induction h with
  | nil => simp [hp.diag]
  | @cons x y z k a _ ih =>
    rw [Nat.cast_succ]
    linarith only [hp.tri x y z,step x y,ih]

/-- The path inequalities, including the radius charge at the last pair. -/
structure Test (L U : Table X) (r : ℝ) : Prop where
  nonneg : 0 ≤ r
  path : ∀ {x y k a}, Walk L x y k a → U x y ≤ a + ((k:ℝ)+1)*r

theorem test (B : Sharp L U) (h : Center L U r p) : Test L U r := by
  refine ⟨h.nonneg,?_⟩
  intro x y k a w
  have l := w.bound h.strict.toPseudo (fun i j => (h.bounds B i j).2)
  linarith only [l,(h.bounds B x y).1]

def costs (L : Table X) (r : ℝ) (x y : X) : Set ℝ :=
  {b | ∃ k a, Walk L x y k a ∧ b = a + k*r}

/-- Path distance with edge lengths L + r. -/
def free (L : Table X) (r : ℝ) (x y : X) : ℝ := sInf (costs L r x y)

theorem le_free {b : ℝ} (h : ∀ {k a}, Walk L x y k a → b ≤ a + k*r) :
    b ≤ free L r x y := by
  refine le_csInf ⟨_,1,L x y,Walk.edge _ _ _,rfl⟩ ?_
  rintro _ ⟨_,_,w,rfl⟩
  exact h w

theorem le_of_test (B : Sharp L U) (h : Test L U r) (w : Walk L x y k a) :
    free L r x y ≤ a + k*r := by
  refine csInf_le ⟨0,?_⟩ ⟨k,a,w,rfl⟩
  rintro _ ⟨j,c,u,rfl⟩
  exact add_nonneg (u.nonneg B) (mul_nonneg (Nat.cast_nonneg _) h.nonneg)

theorem greatest (B : Sharp L U) (h : Center L U r p) (x y : X) :
    p x y ≤ free L r x y :=
  le_free fun w => w.bound h.strict.toPseudo (fun i j => (h.bounds B i j).2)

namespace Test

variable (h : Test L U r)
include h

theorem lower (x y : X) : U x y ≤ free L r x y + r := by
  apply sub_le_iff_le_add.mp
  refine le_free ?_
  intro k a w
  linarith only [h.path w]

theorem direct (B : Sharp L U) (x y : X) : free L r x y ≤ L x y + r := by
  simpa only [Nat.cast_one,one_mul] using le_of_test B h (Walk.edge L x y)

theorem above (B : Sharp L U) (x y : X) : L x y ≤ free L r x y := by
  refine le_free ?_
  intro k a w
  cases w with
  | nil => simp [B.diag]
  | @cons _ p _ j b u =>
    rw [Nat.cast_succ]
    linarith only [B.mixed x p y,h.path u]

theorem swap (B : Sharp L U) (x y : X) : free L r x y ≤ free L r y x :=
  le_free fun w => le_of_test B h (w.reverse B)

theorem tri (B : Sharp L U) (x y z : X) :
    free L r x z ≤ free L r x y + free L r y z := by
  apply sub_le_iff_le_add.mp
  refine le_free ?_
  intro k a w
  rw [sub_le_iff_le_add]
  apply sub_le_iff_le_add'.mp
  refine le_free ?_
  intro j b u
  have step := le_of_test B h (w.append u)
  rw [Nat.cast_add] at step
  linarith only [step]

theorem center (B : Sharp L U) : Center L U r (free L r) := by
  have nn (x y) := (B.nonneg x y).trans (h.above B x y)
  refine of_bounds h.nonneg ⟨⟨nn,?_,fun x y => le_antisymm
    (h.swap B x y) (h.swap B y x),h.tri B⟩,?_⟩ (fun x y => ⟨h.lower x y,h.direct B x y⟩)
  · intro x
    apply le_antisymm _ (nn x x)
    simpa only [Nat.cast_zero,zero_mul,zero_add] using le_of_test B h (Walk.nil x)
  intro x y ne
  rcases h.nonneg.eq_or_lt with z|pos
  · linarith only [h.lower x y,z,B.top.1.pos ne]
  apply pos.trans_le
  refine le_free ?_
  intro k a w
  have step : 1 ≤ k := by
    cases w with
    | nil => exact (ne rfl).elim
    | cons => exact Nat.succ_le_succ (Nat.zero_le _)
  have sk : (1:ℝ) ≤ k := by exact_mod_cast step
  exact le_add_of_nonneg_of_le (w.nonneg B) (le_mul_of_one_le_left pos.le sk)

end Test

theorem criterion (B : Sharp L U) : (∃ p, Center L U r p) ↔ Test L U r := by
  exact ⟨fun ⟨_,h⟩ => h.test B,fun h => ⟨_,h.center B⟩⟩

end Center
end
end CompletionSets
