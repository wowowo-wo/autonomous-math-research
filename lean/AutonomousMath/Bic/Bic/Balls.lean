import Bic.Basic

/-! # Hyperconvexity with prescribed admissible sets -/
open Set
noncomputable section
namespace Bic
variable {X : Type*} [MetricSpace X]

def Hits (A : Set X) (x : X) (r : ℝ) : Prop :=
  ∃ z ∈ A, dist z x ≤ r

def Caps (A : Set X) (x : X) (r : ℝ) : Prop :=
  ∀ z ∈ A, dist z x ≤ r

def Holds (B : Set (X × ℝ)) (z : X) : Prop :=
  ∀ b ∈ B, dist z b.1 ≤ b.2

def PairwiseBalls (B : Set (X × ℝ)) : Prop :=
  ∀ b ∈ B, ∀ c ∈ B, dist b.1 c.1 ≤ b.2 + c.2

theorem through {z x y : X} {r s : ℝ} (hx : dist z x ≤ r) (hy : dist z y ≤ s) :
    dist x y ≤ r+s := by
  apply (dist_triangle x z y).trans
  rw [dist_comm x z]
  exact add_le_add hx hy

theorem admissible_balls (B : Set (X × ℝ)) : Admissible {z | Holds B z} := by
  intro x hx b hb
  exact hx _ _ (fun _ hz => hz b hb)

theorem balls_hit (h : Hyper X) {B : Set (X × ℝ)} (hB : PairwiseBalls B)
    {x : X} {r : ℝ} (hr : 0 ≤ r) (hc : ∀ b ∈ B, dist x b.1 ≤ r + b.2) :
    Hits {z | Holds B z} x r := by
  have hp : PairwiseBalls (insert (x,r) B) := by
    rintro _ (rfl | hb) _ (rfl | hc')
    · simpa using add_nonneg hr hr
    · exact hc _ hc'
    · rw [dist_comm, add_comm]; exact hc _ hb
    · exact hB _ hb _ hc'
  obtain ⟨z, hz⟩ := h _ hp
  exact ⟨z, fun b hb => hz b (Or.inr hb), hz _ (Or.inl rfl)⟩

theorem cap_family (h : Hyper X) {A : Set X} (ha : Admissible A) (hn : A.Nonempty)
    {B : Set (X × ℝ)} (hp : PairwiseBalls B) (he : ∀ b ∈ B, Hits A b.1 b.2) :
    ∃ z ∈ A, Holds B z := by
  let D : Set (X × ℝ) := {b | Caps A b.1 b.2}
  have hb : PairwiseBalls (D ∪ B) := by
    rintro b (h₁|h₁) c (h₂|h₂)
    · obtain ⟨z,hz⟩ := hn
      exact through (h₁ z hz) (h₂ z hz)
    · obtain ⟨z,hz,e⟩ := he c h₂
      exact through (h₁ z hz) e
    · obtain ⟨z,hz,e⟩ := he b h₁
      exact through e (h₂ z hz)
    · exact hp b h₁ c h₂
  obtain ⟨z,hz⟩ := h _ hb
  exact ⟨z, ha z (fun x r hr => hz (x,r) (Or.inl hr)), fun b hb => hz b (Or.inr hb)⟩

theorem adm_inter {A : Set X} (ha : Admissible A) (B : Set (X × ℝ)) :
    Admissible (A ∩ {z | Holds B z}) := by
  intro x hx
  exact ⟨ha x (fun c r hc => hx c r (fun z hz => hc z hz.1)),
    fun b hb => hx _ _ (fun _ hz => hz.2 b hb)⟩

theorem hit_inter (h : Hyper X) {A : Set X} (ha : Admissible A)
    {B : Set (X × ℝ)} (hb : (A ∩ {z | Holds B z}).Nonempty)
    {x : X} {r : ℝ} (hx : Hits A x r) (hc : ∀ b ∈ B, dist x b.1 ≤ r + b.2) :
    Hits (A ∩ {z | Holds B z}) x r := by
  obtain ⟨w,hw,he⟩ := hb
  have hp : PairwiseBalls (insert (x,r) B) := by
    rintro _ (rfl|h₁) _ (rfl|h₂)
    · obtain ⟨z,_,hz⟩ := hx
      exact through hz hz
    · exact hc _ h₂
    · rw [dist_comm, add_comm]; exact hc _ h₁
    · exact through (he _ h₁) (he _ h₂)
  have hv : ∀ b ∈ insert (x,r) B, Hits A b.1 b.2 := by
    rintro _ (rfl | h₁)
    · exact hx
    · exact ⟨w,hw,he _ h₁⟩
  obtain ⟨z,hz,hh⟩ := cap_family h ha ⟨w, hw⟩ hp hv
  exact ⟨z, ⟨hz,fun b h₁ => hh b (Or.inr h₁)⟩, hh _ (Or.inl rfl)⟩

end Bic
