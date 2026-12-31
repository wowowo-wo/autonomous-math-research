import Light.ArcEnergy

namespace Light
open Set
variable {X : Type*} [MetricSpace X]

/-- A finite concatenation of round edges, recorded by all its time-vertex pairs. -/
inductive MeshRoute (E : X → X → Prop) (L : ℝ) :
    ℝ → ℝ → X → X → Set (ℝ × X) → Prop where
  | edge {a b : ℝ} {x y : X} (h : E x y) (len : b - a = L)
      (pos : 0 < L) (le : dist x y ≤ L) : MeshRoute E L a b x y {(a,x), (b,y)}
  | join {a b c : ℝ} {x y z : X} {S T : Set (ℝ × X)}
      (left : MeshRoute E L a b x y S) (right : MeshRoute E L b c y z T) :
      MeshRoute E L a c x z (S ∪ T)

namespace MeshRoute
variable {E : X → X → Prop} {a b L : ℝ} {x y : X} {S : Set (ℝ × X)}

theorem ends (h : MeshRoute E L a b x y S) : (a,x) ∈ S ∧ (b,y) ∈ S := by
  induction h with
  | edge => simp
  | join _ _ hl hr => exact ⟨Or.inl hl.1, Or.inr hr.2⟩

theorem ordered (h : MeshRoute E L a b x y S) : a ≤ b := by
  induction h with
  | edge => linarith
  | join _ _ hl hr => exact hl.trans hr

theorem inside (h : MeshRoute E L a b x y S) :
    ∀ t z, (t,z) ∈ S → t ∈ Icc a b := by
  induction h with
  | edge =>
    intro t z hz
    simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at hz
    rcases hz with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> constructor <;> linarith
  | join l r hl hr =>
    rintro t z (hz|hz)
    · exact ⟨(hl t z hz).1, (hl t z hz).2.trans r.ordered⟩
    · exact ⟨l.ordered.trans (hr t z hz).1, (hr t z hz).2⟩

theorem control (h : MeshRoute E L a b x y S) :
    ∀ t z, (t,z) ∈ S → ∀ u w, (u,w) ∈ S → dist z w ≤ dist t u := by
  induction h with
  | @edge a b x y _ len pos le =>
    intro t z hz u w hw
    simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at hz hw
    rcases hz with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases hw with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simp
    · rw [dist_comm t, Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith
    · rw [dist_comm z, Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith
    · simp
  | @join a b c x y z S T l r hl hr =>
    have cross : ∀ t p, (t,p) ∈ S → ∀ u q, (u,q) ∈ T → dist p q ≤ dist t u := by
      intro t p hp u q hq
      have tb := (l.inside t p hp).2
      have bu := (r.inside u q hq).1
      apply (dist_triangle p y q).trans
      apply (add_le_add (hl t p hp b y l.ends.2) (hr b y r.ends.1 u q hq)).trans
      rw [Real.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr tb),
        abs_of_nonpos (sub_nonpos.mpr bu), abs_of_nonpos (sub_nonpos.mpr (tb.trans bu))]
      linarith
    rintro t p (hp|hp) u q (hq|hq)
    · exact hl t p hp u q hq
    · exact cross t p hp u q hq
    · rw [dist_comm p, dist_comm t]
      exact cross u q hq t p hp
    · exact hr t p hp u q hq

theorem near (h : MeshRoute E L a b x y S) (t : ℝ) (ht : t ∈ Icc a b) :
    ∃ u z, (u,z) ∈ S ∧ dist t u ≤ L := by
  induction h with
  | @edge a b x y _ len _ _ =>
    refine ⟨a,x,by simp,?_⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    linarith [ht.2]
  | @join a b c x y z S T l r hl hr =>
    rcases le_total t b with h|h
    · obtain ⟨u,w,hw,du⟩ := hl ⟨ht.1,h⟩
      exact ⟨u,w,Or.inl hw,du⟩
    obtain ⟨u,w,hw,du⟩ := hr ⟨h,ht.2⟩
    exact ⟨u,w,Or.inr hw,du⟩

end MeshRoute
end Light
