import RankFour.CycleData
import Mathlib.Tactic.FinCases

/-! A multiplication table with signed readouts. Each value has two copies
in the first two positions and an inverse in the third. Four baselines
make these tests independent of all choices of coordinates. -/

namespace RankFour.Signed

open CycleGraph

structure Gates (A L β : Type) where
  unit : A
  left : L → A
  right : L → A
  out : L → A
  read : β → A
  neg : β → Bool

namespace Gates

abbrev Index (A : Type) := Slot ⊕ A ⊕ A ⊕ A
abbrev Test (A L β : Type) := Fin 2 ⊕ A ⊕ A ⊕ L ⊕ β

variable {A L β : Type} (g : Gates A L β)

private def base (i : Slot) : Index A := .inl i
private def first (a : A) : Index A := .inr (.inl a)
private def second (a : A) : Index A := .inr (.inr (.inl a))
private def back (a : A) : Index A := .inr (.inr (.inr a))

private def slot : Index A → Slot
  | .inl i => i
  | .inr (.inl _) => 0
  | .inr (.inr (.inl _)) => 1
  | .inr (.inr (.inr _)) => 2

private def wire : Test A L β → Slot → Index A
  | .inl i => if i = 0 then base else ![first g.unit, base 1, base 2, base 3]
  | .inr (.inl a) => ![first a, base 1, back a, base 3]
  | .inr (.inr (.inl a)) => ![base 0, second a, back a, base 3]
  | .inr (.inr (.inr (.inl l))) =>
      ![first (g.right l), second (g.left l), back (g.out l), base 3]
  | .inr (.inr (.inr (.inr b))) => ![first (g.read b), base 1, base 2, base 3]

private def sign : Test A L β → Slot → Bool
  | .inr (.inr (.inr (.inr b))), i => if i = 0 then g.neg b else false
  | _, _ => false

def data : Data (Index A) (Test A L β) where
  slot := slot
  wire := g.wire
  neg := g.sign
  correct := by
    rintro (i | a | a | l | b) j
    · fin_cases i <;> fin_cases j <;> rfl
    all_goals fin_cases j <;> rfl

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]

private def adjust (v : Index A → (Module.End K E)ˣ) (i : Slot) : (Module.End K E)ˣ :=
  ![1, v (base 0), v (base 1) * v (base 0), v (base 2) * v (base 1) * v (base 0)] i

private def norm (v : Index A → (Module.End K E)ˣ) (j : Index A) : (Module.End K E)ˣ :=
  (adjust v (slot j + 1))⁻¹ * v j * adjust v (slot j)

private theorem norm_product (v : Index A → (Module.End K E)ˣ) (t : Test A L β) :
    g.data.product (norm v) t = g.data.product v t := by
  have hf (i : Slot) :
      g.data.factor (norm v) t i = (adjust v (i+1))⁻¹ * g.data.factor v t i * adjust v i := by
    have e : slot (g.data.wire t i) = i := g.data.correct t i
    simp only [Data.factor, norm, e]
    split <;> simp
  unfold Data.product
  rw [hf, hf, hf, hf]
  change (1 : (Module.End K E)ˣ)⁻¹ * _ * adjust v 3 * ((adjust v 3)⁻¹ * _ * adjust v 2) *
    ((adjust v 2)⁻¹ * _ * adjust v 1) * ((adjust v 1)⁻¹ * _ * 1) = _
  simp [mul_assoc]

private theorem normalized (v : Index A → (Module.End K E)ˣ)
    (h : ∀ t, g.data.product v t = 1) (z : ∀ i, v (base i) = 1) :
    v (first g.unit) = 1 ∧
    (∀ l, v (first (g.out l)) = v (first (g.left l)) * v (first (g.right l))) ∧
    ∀ b, (if g.neg b then -v (first (g.read b)) else v (first (g.read b))) = 1 := by
  have inv (a : A) : v (back a) * v (first a) = 1 := by
    have e : v (base 3) * v (back a) * v (base 1) * v (first a) = 1 := h (.inr (.inl a))
    simpa [z] using e
  have copy (a : A) : v (second a) = v (first a) := by
    have e : v (base 3) * v (back a) * v (second a) * v (base 0) = 1 :=
      h (.inr (.inr (.inl a)))
    apply mul_left_cancel (a := v (back a))
    rw [inv]
    simpa [z] using e
  refine ⟨?_, ?_, ?_⟩
  · have e : v (base 3) * v (base 2) * v (base 1) * v (first g.unit) = 1 := h (.inl 1)
    simpa [z] using e
  · intro l
    have e : v (base 3) * v (back (g.out l)) * v (second (g.left l)) * v (first (g.right l)) = 1 :=
      h (.inr (.inr (.inr (.inl l))))
    apply mul_left_cancel (a := v (back (g.out l)))
    rw [inv]
    simpa [z, copy, mul_assoc] using e.symm
  · intro b
    have e : v (base 3) * v (base 2) * v (base 1) *
        (if g.neg b then -v (first (g.read b)) else v (first (g.read b))) = 1 :=
      h (.inr (.inr (.inr (.inr b))))
    simpa [z] using e

variable (H : Subgroup (Module.End K E)ˣ)

theorem extract (v : Index A → (Module.End K E)ˣ) (hv : ∀ j, v j ∈ H)
    (h : ∀ t, g.data.product v t = 1) :
    ∃ f : A → (Module.End K E)ˣ, (∀ a, f a ∈ H) ∧ f g.unit = 1 ∧
    (∀ l, f (g.out l) = f (g.left l) * f (g.right l)) ∧
    ∀ b, (if g.neg b then -f (g.read b) else f (g.read b)) = 1 := by
  refine ⟨fun a => norm v (first a), ?_, g.normalized (norm v)
    (fun t => (g.norm_product v t).trans (h t)) ?_⟩
  · have ha (i : Slot) : adjust v i ∈ H := by
      fin_cases i
      · exact H.one_mem
      · exact hv _
      · exact H.mul_mem (hv _) (hv _)
      · exact H.mul_mem (H.mul_mem (hv _) (hv _)) (hv _)
    exact fun _ => H.mul_mem (H.mul_mem (H.inv_mem (ha _)) (hv _)) (ha _)
  intro i
  fin_cases i
  · change (v (base 0))⁻¹ * v (base 0) * 1 = 1
    simp
  · change (v (base 1) * v (base 0))⁻¹ * v (base 1) * v (base 0) = 1
    rw [mul_assoc, inv_mul_cancel]
  · change (v (base 2) * v (base 1) * v (base 0))⁻¹ * v (base 2) *
      (v (base 1) * v (base 0)) = 1
    rw [mul_assoc, ← mul_assoc (v (base 2)), inv_mul_cancel]
  · change (1 : (Module.End K E)ˣ)⁻¹ * v (base 3) * (v (base 2) * v (base 1) * v (base 0)) = 1
    rw [inv_one, one_mul, ← mul_assoc, ← mul_assoc]
    exact h (.inl 0)

/-- All intermediate tests are exact. A final test has precisely the signed
value of the corresponding readout, with no conjugation. -/
theorem extend (f : A → (Module.End K E)ˣ) (hf : ∀ a, f a ∈ H) (e : f g.unit = 1)
    (m : ∀ l, f (g.out l) = f (g.left l) * f (g.right l)) :
    ∃ v : Index A → (Module.End K E)ˣ, (∀ j, v j ∈ H) ∧
      ∀ t, g.data.product v t = 1 ∨
        ∃ b, g.data.product v t = if g.neg b then -f (g.read b) else f (g.read b) := by
  refine ⟨Sum.elim (fun _ => 1) (Sum.elim f (Sum.elim f (fun a => (f a)⁻¹))), ?_, ?_⟩
  · rintro (i | a | a | a)
    · exact H.one_mem
    · exact hf a
    · exact hf a
    · exact H.inv_mem (hf a)
  rintro (i | a | a | l | b)
  · left
    fin_cases i
    · change (1 : (Module.End K E)ˣ) * 1 * 1 * 1 = 1
      simp
    · change 1 * 1 * 1 * f g.unit = 1
      simp [e]
  · left
    change 1 * (f a)⁻¹ * 1 * f a = 1
    simp
  · left
    change 1 * (f a)⁻¹ * f a * 1 = 1
    simp
  · left
    change 1 * (f (g.out l))⁻¹ * f (g.left l) * f (g.right l) = 1
    rw [one_mul, mul_assoc, m, inv_mul_cancel]
  · right
    refine ⟨b, ?_⟩
    change 1 * 1 * 1 * (if g.neg b then -f (g.read b) else f (g.read b)) = _
    simp

end Gates
end RankFour.Signed
