import Bic.CompatibleBalls

/-! # Equilateral sets in the same ball as the terminals -/
noncomputable section
namespace Bic.Rank

variable {X : Type*} [MetricSpace X] {x y o : X} {s r R : ℝ} {n : ℕ}

/-- An equilateral set indexed by all binary strings. -/
def Binary (o : X) (R s : ℝ) (n : ℕ) : Prop :=
  ∃ f : (Fin n → Bool) → X, (∀ i, dist (f i) o ≤ R) ∧ ∀ i j, i ≠ j → dist (f i) (f j) = s

namespace Block
variable (B : Block x y s n)

lemma realize (h : Hyperconvex X) (_hs : 0 ≤ s) (hR : 0 ≤ R)
    (ho : ∀ i, dist o (B.point i) ≤ R)
    (f : Label (n+1) → ℝ) (hf : ∀ i, |f i| ≤ s/2) (hf' : ∀ i, f i + f (flip _ i) = 0)
    {c : X} (hr : 0 ≤ r) (hd : dist o c ≤ R+r)
    (hc : ∀ i, dist c (B.point i) ≤ r+(B.weight i+f i)) :
    ∃ z, dist z o ≤ R ∧ dist z c ≤ r ∧ ∀ i, dist z (B.point i) = B.weight i+f i := by
  have ha (i j) : dist (B.point i) (B.point j) ≤ B.weight i+f i+(B.weight j+f j) := by
    by_cases he : j = flip _ i
    · subst j; linarith only [B.opposite i,hf' i]
    linarith only [B.unmatched i j he,(abs_le.mp (hf i)).1,(abs_le.mp (hf j)).1]
  obtain ⟨z,hz,hz',hg⟩ := h.fill B.point (fun i => B.weight i+f i) ha hc
    (fun i => by linarith only [B.loop i,(abs_le.mp (hf i)).1,ho i]) hr hR hd
  refine ⟨z,hz,hz',fun i => (hg i).antisymm ?_⟩
  linarith only [dist_triangle_left (B.point i) (B.point (flip _ i)) z,
    B.opposite i,hf' i,hg (flip _ i)]

def sign (s : ℝ) (v : Fin (n+1) → Bool) (i : Label (n+1)) :=
  if i.2 = v i.1 then s/2 else -(s/2)

theorem vertices (h : Hyperconvex X) (hs : 0 ≤ s) (hR : 0 ≤ R)
    (ho : ∀ i, dist o (B.point i) ≤ R) : Binary o R s (n+1) := by
  obtain ⟨c,hco,_,hc⟩ := B.realize h hs hR ho (fun _ => 0) (by simp; linarith)
    (by simp) hR (show dist o o ≤ R+R by rw [dist_self]; linarith)
    (fun i => by linarith only [ho i,B.loop i,hs])
  have point_at (v : Fin (n+1) → Bool) :
      ∃ z, dist z o ≤ R ∧ dist z c ≤ s/2 ∧
        ∀ i, dist z (B.point i) = B.weight i + sign s v i := by
    have hb (i) : |sign s v i| ≤ s/2 := by
      unfold sign
      split <;> rw [abs_le] <;> constructor <;> linarith
    refine B.realize h hs hR ho (sign s v) hb ?_ (by linarith)
      (by rw [dist_comm]; linarith) ?_
    · rintro ⟨i,t⟩
      cases t <;> cases hv : v i <;> simp [flip,sign,hv]
    · intro i
      linarith only [hc i,(abs_le.mp (hb i)).1]
  choose g hg hgc hgp using point_at
  refine ⟨g,hg,?_⟩
  intro v w hvw
  apply le_antisymm
  · linarith only [hgc v,hgc w,dist_triangle_right (g v) (g w) c]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hvw
  let j := (i,v i)
  have hv : sign s v j = s/2 := ite_eq_left rfl
  have hw : sign s w j = -(s/2) := ite_eq_right hi
  linarith only [hv,hw,hgp v j,hgp w j,dist_triangle (g v) (g w) (B.point j)]

end Block
end Bic.Rank
