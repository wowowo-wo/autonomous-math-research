import PlanarHull.Minimal
import PlanarHull.Grid

/-! # Simultaneous extension into the extremal function model -/


namespace PlanarHull
noncomputable section


variable {A I : Type*} {w : ℤ → ℕ} {r : A → A → ℝ}

structure Metric (r : A → A → ℝ) : Prop where
  diag : ∀ a, r a a = 0
  sym : ∀ a b, r a b = r b a
  tri : ∀ a b c, r a c ≤ r a b + r b c

def coupled (w : ℤ → ℕ) (r : A → A → ℝ) (p q : A × Pt) := dist w p.2 q.2 - r p.1 q.1

variable {F : A × Pt → ℝ}

theorem offset (m : Metric r) (k : Extremal (coupled w r) F)
    (a b : A) (x : Pt) : F (a,x) ≤ F (b,x) + r a b := by
  apply le_of_forall_pos_le_add
  intro ε h
  obtain ⟨⟨c,y⟩,lt⟩ := k.2 (a,x) ε h
  have g := k.1 (b,x) (c,y)
  simp only [coupled] at lt g
  linarith [m.tri b a c,m.sym b a]

theorem fiber (m : Metric r) (k : Extremal (coupled w r) F) (a : A) :
    Extremal (dist w) (fun x => F (a,x)) := by
  constructor
  · intro i j
    simpa only [coupled,m.diag,sub_zero] using k.1 (a,i) (a,j)
  intro x ε h
  obtain ⟨⟨b,y⟩,lt⟩ := k.2 (a,x) ε h
  simp only [coupled] at lt
  exact ⟨y,by linarith [offset m k a b y]⟩

def envelope (w : ℤ → ℕ) (P : I → Pt) (u : A → I → ℝ) (p : A × Pt) :=
  sInf (Set.range fun i => dist w p.2 (P i) + u p.1 i)

/-- A prescribed family of upper bounds can be tightened simultaneously.
Coupling across the parameter space keeps every distance bound. -/
theorem lift [Nonempty I] (m : Metric r) (P : I → Pt) (u : A → I → ℝ)
    (cover : ∀ a b i j, dist w (P i) (P j) ≤ u a i + u b j + r a b) :
    ∃ G : A → Pt → ℝ, (∀ a, Extremal (dist w) (G a)) ∧
      (∀ a i, G a (P i) ≤ u a i) ∧ ∀ a b x, |G a x-G b x| ≤ r a b := by
  have start : Major (coupled w r) (envelope w P u) := by
    rintro ⟨a,x⟩ ⟨b,y⟩
    apply inf_sum (Set.range_nonempty _) (Set.range_nonempty _)
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    simp only [coupled]
    linarith [dist_triangle w x (P i) y,dist_triangle w (P i) (P j) y,
      dist_comm w (P j) y,cover a b i j]
  obtain ⟨F,le,k⟩ := tighten start (by intro p; simp [coupled,m.diag,dist_self])
    (by intro p q; unfold coupled; rw [dist_comm w,m.sym])
  refine ⟨fun a x => F (a,x),fiber m k,?_,?_⟩
  · intro a i
    have nn (j : I) : 0 ≤ u a j := by
      have q := cover a a j j
      rw [m.diag,dist_self] at q
      linarith
    apply (le (a,P i)).trans
    unfold envelope
    have bnd : BddBelow (Set.range fun j => dist w (P i) (P j)+u a j) := by
      refine ⟨0,?_⟩
      rintro _ ⟨j,rfl⟩
      exact add_nonneg ((Nat.cast_nonneg _).trans (dist_ge w _ _)) (nn j)
    exact (csInf_le bnd (Set.mem_range_self i)).trans (by simp [dist_self])
  intro a b x
  exact abs_le.mpr ⟨by linarith [offset m k b a x,m.sym b a],by linarith [offset m k a b x]⟩

end
end PlanarHull
