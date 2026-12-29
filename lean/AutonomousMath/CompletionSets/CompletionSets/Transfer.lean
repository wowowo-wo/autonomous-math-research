import CompletionSets.Lift

/-! # Excess and Hausdorff distance at a prescribed radius -/

namespace CompletionSets
noncomputable section
open scoped Classical
variable {X : Type*}

variable {L U L' U' w d : Table X}

def Directed (w L U L' U' : Table X) : Prop :=
  ∀ x y, U x y ≤ U' x y + w x y ∧ L' x y ≤ L x y + w x y

theorem transferred (B : Sharp L U) (t : Transfer w L U L' U') :
    Directed w L U L' U' := by
  intro x y
  obtain ⟨q,hq,cq⟩ := t U B.top
  refine ⟨(cq x y).1.trans (add_le_add_left (hq.2 x y).2 _),?_⟩
  apply sub_le_iff_le_add.mp
  apply B.low
  intro p hp
  obtain ⟨r,hr,cr⟩ := t p hp
  exact sub_le_iff_le_add.mpr ((hr.2 x y).1.trans (cr x y).2)

def UniformAway (w : Table X) : Prop := ∃ δ : ℝ, 0 < δ ∧ ∀ x y, x ≠ y → δ ≤ w x y

theorem transfer_star (B : Sharp L' U') (nn : ∀ x, 0 ≤ w x x)
    (s : Star w) (ok : Finite X ∨ UniformAway w)
    (h : Directed w L U L' U') : Transfer w L U L' U' := by
  obtain ⟨c,hc,eq⟩ := s
  intro d m
  have pass : Pass L' U' d c := by
    refine ⟨hc,?_,?_⟩
    · intro x y
      by_cases e : x = y
      · subst y
        simpa only [B.diag,added] using add_nonneg (add_nonneg (m.1.nn x x) (hc x)) (hc x)
      unfold added
      rw [add_assoc,← eq x y e]
      exact (h x y).2.trans (add_le_add_left (m.2 x y).1 _)
    intro x y
    by_cases e : x = y
    · subst y
      rw [m.1.diag]
      exact add_nonneg (add_nonneg (B.top.1.nn x x) (hc x)) (hc x)
    unfold added
    rw [add_assoc,← eq x y e]
    exact (m.2 x y).2.trans (h x y).1
  have st : Strict (via U' (added d c)) := by
    rcases ok with hX|⟨δ,hδ,lo⟩
    · exact pass.finite B m.1
    exact pass.separated B m.1.toPseudo hδ fun a b ne => (lo a b ne).trans_eq (eq _ _ ne)
  refine ⟨_,⟨st,pass.inside B m.1.toPseudo⟩,?_⟩
  intro x y
  by_cases e : x = y
  · subst y
    simpa [m.1.diag,st.diag] using nn x
  rw [eq x y e]
  exact pass.close B m.1.toPseudo x y

theorem endpoint_of_star (nn : ∀ x, 0 ≤ w x x) (s : Star w)
    (ok : Finite X ∨ UniformAway w) : EndpointTest w :=
  fun _ _ _ _ _ B a b => transfer_star B nn s ok fun x y => ⟨(b x y).1,(a x y).2⟩

theorem excess_iff (A : Sharp L U) (B : Sharp L' U') {r : ℝ} (hr : 0 ≤ r) :
    Transfer (fun _ _ => r) L U L' U' ↔ Directed (fun _ _ => r) L U L' U' := by
  refine ⟨transferred A,fun h => ?_⟩
  rcases hr.eq_or_lt with e|pos
  · subst r
    intro d hd
    refine ⟨d,⟨hd.1,?_⟩,by intro x y; simp⟩
    intro x y
    simpa using And.intro ((h x y).2.trans (add_le_add_left (hd.2 x y).1 0))
      ((hd.2 x y).2.trans (h x y).1)
  apply transfer_star B (fun _ => hr) _ (.inr ⟨r,pos,fun _ _ _ => le_rfl⟩) h
  exact ⟨fun _ => r/2,fun _ => half_pos pos |>.le,fun _ _ _ => (add_halves r).symm⟩

theorem hausdorff_iff (A : Sharp L U) (B : Sharp L' U') {r : ℝ} (hr : 0 ≤ r) :
    Transfer (fun _ _ => r) L U L' U' ∧ Transfer (fun _ _ => r) L' U' L U ↔
    Within (fun _ _ => r) L L' ∧ Within (fun _ _ => r) U U' := by
  rw [excess_iff A B hr,excess_iff B A hr]
  exact ⟨fun ⟨a,b⟩ => ⟨fun x y => ⟨(b x y).2,(a x y).2⟩,fun x y => ⟨(a x y).1,(b x y).1⟩⟩,
    fun ⟨a,b⟩ => ⟨fun x y => ⟨(b x y).1,(a x y).2⟩,fun x y => ⟨(b x y).2,(a x y).1⟩⟩⟩

end
end CompletionSets
