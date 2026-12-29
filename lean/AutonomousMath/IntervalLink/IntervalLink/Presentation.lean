import IntervalLink.Interleaving

/- Adapted from the ComponentCosts package of preprint 020 by Ryo Fukano. -/

/-! A relation budget ranges over all interleaved finite presentations.
The number and grades of the auxiliary free generators are unrestricted. -/

namespace IntervalLink.Linear

open Module
open scoped Classical

variable {X I : Type} {K Y Z L : Type} [Field K]
    [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z]
    (R : I → Set X)

def Presented (A : Levels I K Y) (c : ℝ) (r : ℕ) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module K V) (J : Type) (_ : Fintype J)
    (B : Levels I K V) (_ : Frame R B J)
    (D : Type) (_ : Fintype D) (j : D → I) (s : D → ℝ) (v : D → V),
    Fintype.card D ≤ r ∧ (∀ l, 0 ≤ s l) ∧
    (∀ i t, 0 ≤ t → B.rel i t = generated R K j s v i t) ∧
    (∀ i t, 0 ≤ t → B.rel i t ≤ B.act i t) ∧ Interleaved R A B c

theorem generated_mono (j : L → I) (s : L → ℝ) (v : L → Y)
    {i i' : I} {t t' : ℝ} (hi : R i ⊆ R i') (ht : t ≤ t') :
    generated R K j s v i t ≤ generated R K j s v i' t' := by
  apply generated_le
  intro l hl
  exact generator_mem R K j s v l i' t' ⟨Set.Subset.trans hl.1 hi, hl.2.trans ht⟩

/-- Substitute a linear map into a list of relations and rescale their
birth times. The target time need only dominate all the new births. -/
theorem substitute (j : L → I) (s : L → ℝ) (v : L → Y) (G : Y →ₗ[K] Z)
    (i : I) (t c : ℝ) (hc : 0 ≤ c) (x : Y) (hx : x ∈ generated R K j s v i t) :
    G x ∈ generated R K j (fun l => c * s l) (G ∘ v) i (c*t) := by
  let W := generated R K j (fun l => c * s l) (G ∘ v) i (c*t)
  have h : generated R K j s v i t ≤ W.comap G := by
    apply generated_le
    intro l hl
    exact generator_mem R K j (fun l => c * s l) (G ∘ v) l i (c*t)
      ⟨hl.1, mul_le_mul_of_nonneg_left hl.2 hc⟩
  exact h hx

def Sandwich (A : Levels I K Y) (q : ℝ) (r : ℕ) : Prop :=
  ∃ (D : Type) (_ : Fintype D) (j : D → I) (s : D → ℝ) (v : D → Y),
    Fintype.card D ≤ r ∧ (∀ l, 0 ≤ s l) ∧
    ∀ i t, 0 ≤ t →
      generated R K j s v i t ≤ A.rel i t ∧
      A.rel i t ≤ generated R K j s v i (q*t)

variable {R} {A : Levels I K Y} {c : ℝ} {r : ℕ} {J : Type}

theorem sandwich_of_presented (e : Frame R A J)
    (ht : ∀ j, e.time j = 0) (hz : ∀ i, A.rel i 0 = ⊥)
    (sub : ∀ i t, 0 ≤ t → A.rel i t ≤ A.act i t)
    (mono : ∀ i i' t t', 0 ≤ t → R i ⊆ R i' → t ≤ t' → A.rel i t ≤ A.rel i' t')
    (hc : 0 ≤ c) (h : Presented R A c r) : Sandwich R A (c*c) r := by
  obtain ⟨V,groupV,moduleV,J',finJ',B,e',D,finD,j,s,v,cost,hs,rels,sub',f,g,gf,_⟩ := h
  let G := lift e' g
  refine ⟨D,finD,j,fun l => c * s l,G ∘ v,cost,fun l => mul_nonneg hc (hs l),?_⟩
  intro i t htime
  constructor
  · apply generated_le
    intro l hl
    apply mono _ _ _ _ (mul_nonneg hc (hs l)) hl.1 hl.2
    apply lift_rel e' g sub' _ _ (hs l)
    rw [rels _ _ (hs l)]
    exact generator_mem R K j s v l _ _ ⟨Set.Subset.rfl,le_rfl⟩
  · intro x hx
    have m := lift_rel e f sub i t htime x hx
    rw [rels _ _ (mul_nonneg hc htime)] at m
    have z := substitute R j s v G i (c*t) c hc _ m
    have key : G (lift e f x) = x := LinearMap.congr_fun
      (lift_retract e e' f g sub' hc gf ht hz) x
    rw [key, ← mul_assoc] at z
    exact z

private def identityShift {B : Levels I K Y}
    (act : ∀ i t, 0 ≤ t → A.act i t ≤ B.act i (c*t))
    (rel : ∀ i t, 0 ≤ t → A.rel i t ≤ B.rel i (c*t)) :
    ShiftMap R A B c where
  app := fun _ _ x => x
  sends := fun i t h _ hx => act i t h hx
  zero := fun _ _ _ => Submodule.zero_mem _
  add := fun _ _ _ _ _ _ _ => by rw [sub_self]; exact Submodule.zero_mem _
  smul := fun _ _ _ _ _ _ => by rw [sub_self]; exact Submodule.zero_mem _
  respects := fun i t h _ _ _ _ hxy => rel i t h hxy
  natural := fun _ _ _ _ _ _ _ _ _ => by rw [sub_self]; exact Submodule.zero_mem _

theorem presented_of_sandwich [Fintype J] (e : Frame R A J)
    (ht : ∀ j, e.time j = 0) (sub : ∀ i t, 0 ≤ t → A.rel i t ≤ A.act i t)
    (hc : 0 < c) (h : Sandwich R A (c*c) r) : Presented R A c r := by
  obtain ⟨D,finD,j,s,v,cost,hs,bounds⟩ := h
  let B : Levels I K Y := ⟨A.act,fun i t => generated R K j s v i (c*t)⟩
  let e' : Frame R B J := ⟨e.basis,e.place,e.time,e.nonneg,e.active⟩
  have same (i : I) (t t' : ℝ) (h : 0 ≤ t) (h' : 0 ≤ t') :
      A.act i t ≤ A.act i t' := by
    rw [← e.active _ _ h, ← e.active _ _ h']
    apply generated_le
    intro l hl
    exact generator_mem R K _ _ _ l i t' ⟨hl.1, (ht l).le.trans h'⟩
  refine ⟨Y,inferInstance,inferInstance,J,inferInstance,B,e',D,finD,j,fun l => s l / c,
    v,cost,fun l => div_nonneg (hs l) hc.le,?_,?_,?_⟩
  · intro i t _
    change generated R K j s v i (c*t) = _
    unfold generated
    simp only [div_le_iff₀ hc,mul_comm t c]
  · intro i t h
    have nn := mul_nonneg hc.le h
    exact (bounds i _ nn).1.trans ((sub i _ nn).trans (same i _ _ nn h))
  · have act : ∀ i t, 0 ≤ t → A.act i t ≤ A.act i (c*t) :=
      fun i t h => same i t _ h (mul_nonneg hc.le h)
    have f : ∀ i t, 0 ≤ t → A.rel i t ≤ B.rel i (c*t) := by
      intro i t h
      change A.rel i t ≤ generated R K j s v i (c*(c*t))
      rw [← mul_assoc]
      exact (bounds i t h).2
    have g : ∀ i t, 0 ≤ t → B.rel i t ≤ A.rel i (c*t) :=
      fun i t h => (bounds i _ (mul_nonneg hc.le h)).1
    refine ⟨identityShift (A := A) (B := B) act f, identityShift (A := B) (B := A) act g,
      ?_,?_⟩
    · intro i t _ x _
      change x - x ∈ _
      rw [sub_self]
      exact Submodule.zero_mem _
    · intro i t _ y _
      change y - y ∈ _
      rw [sub_self]
      exact Submodule.zero_mem _

/-- Only the initial presentation must have all generators present at
time zero in their respective birth ranges, with no relations at time zero. -/
theorem presentation_iff [Fintype J] (e : Frame R A J)
    (ht : ∀ j, e.time j = 0) (hz : ∀ i, A.rel i 0 = ⊥)
    (sub : ∀ i t, 0 ≤ t → A.rel i t ≤ A.act i t)
    (mono : ∀ i i' t t', 0 ≤ t → R i ⊆ R i' → t ≤ t' → A.rel i t ≤ A.rel i' t')
    (hc : 0 < c) : Presented R A c r ↔ Sandwich R A (c*c) r :=
  ⟨sandwich_of_presented e ht hz sub mono hc.le, presented_of_sandwich e ht sub hc⟩

end IntervalLink.Linear
