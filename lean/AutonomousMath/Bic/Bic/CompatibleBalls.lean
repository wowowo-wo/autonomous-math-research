import Bic.ThickMatching

/-! # Intersections of compatible closed balls -/
noncomputable section
namespace Bic.Rank

/-- The ball intersection property. This unfolds to the same predicate
as Hyper in the proof of the example. -/
def Hyperconvex (X : Type*) [MetricSpace X] : Prop :=
  ∀ B : Set (X × ℝ), (∀ b ∈ B, ∀ c ∈ B, dist b.1 c.1 ≤ b.2 + c.2) →
    ∃ x : X, ∀ b ∈ B, dist x b.1 ≤ b.2

variable {X : Type*} [MetricSpace X] {x y o : X} {r R : ℝ} {n : ℕ}

/-- Intersect balls indexed by a family and its two extra anchors. -/
lemma Hyperconvex.fill (h : Hyperconvex X) {I : Type} (a : I → X) (f : I → ℝ)
    (ha : ∀ i j, dist (a i) (a j) ≤ f i+f j)
    {c : X} (hc : ∀ i, dist c (a i) ≤ r+f i) (ho : ∀ i, dist o (a i) ≤ R+f i)
    (hr : 0 ≤ r) (hR : 0 ≤ R) (hd : dist o c ≤ R+r) :
    ∃ z, dist z o ≤ R ∧ dist z c ≤ r ∧ ∀ i, dist z (a i) ≤ f i := by
  let B : Set (X × ℝ) := {b | b = (o,R) ∨ b = (c,r) ∨ ∃ i, b = (a i,f i)}
  have hh : ∀ b ∈ B, ∀ d ∈ B, dist b.1 d.1 ≤ b.2 + d.2 := by
    rintro b (rfl|rfl|⟨i,rfl⟩) d (rfl|rfl|⟨j,rfl⟩) <;> simp only [dist_self]
    · linarith
    · exact hd
    · exact ho j
    · rwa [dist_comm,add_comm]
    · linarith
    · exact hc j
    · rw [dist_comm,add_comm]; exact ho i
    · rw [dist_comm,add_comm]; exact hc i
    · exact ha i j
  obtain ⟨z,hz⟩ := h B hh
  exact ⟨z,hz (o,R) (Or.inl rfl),hz (c,r) (Or.inr (Or.inl rfl)),
    fun i => hz (a i,f i) (Or.inr (Or.inr ⟨i,rfl⟩))⟩

namespace Block
variable {s : ℝ} (B : Block x y s n)

def point (i : Label (n+1)) := if i.2 then B.left i.1 else B.right i.1
def weight (i : Label (n+1)) := if i.2 then B.p i.1 else B.q i.1

lemma opposite (i : Label (n+1)) :
    dist (B.point i) (B.point (flip _ i)) = B.weight i + B.weight (flip _ i) := by
  rcases i with ⟨i,_|_⟩ <;> simp [point,weight,flip,dist_comm (B.right i),B.exactPair,add_comm]

lemma unmatched (i j : Label (n+1)) (h : j ≠ flip _ i) :
    dist (B.point i) (B.point j)+s ≤ B.weight i+B.weight j := by
  rcases i with ⟨i,_|_⟩ <;> rcases j with ⟨j,_|_⟩ <;> simp [point,weight,flip] at h ⊢
  · exact B.sameR _ _
  · rw [dist_comm,add_comm (B.q i)]; exact B.across _ _ h
  · exact B.across _ _ (Ne.symm h)
  · exact B.sameL _ _

lemma loop (i : Label (n+1)) : s ≤ 2*B.weight i := by
  have hh := B.unmatched i i (by rcases i with ⟨i,_|_⟩ <;> simp [flip])
  rw [dist_self] at hh
  linarith

end Block
end Bic.Rank
