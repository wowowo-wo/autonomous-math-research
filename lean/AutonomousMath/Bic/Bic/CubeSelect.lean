import Bic.Basic

/-! # Isometric cubes in a sphere from countably many antipodal pairs -/
noncomputable section
open Set
namespace Bic

abbrev Box (δ : ℕ → ℝ) := {a : ℕ → ℝ // ∀ j, |a j| ≤ δ j}

def BoxGap {δ : ℕ → ℝ} (x y : Box δ) := ⨆ j : ℕ, |x.val j - y.val j|

theorem le_BoxGap {δ : ℕ → ℝ} {ρ : ℝ} (hδ : ∀ i, δ i ≤ ρ) (a b : Box δ) (i : ℕ) :
    |a.val i - b.val i| ≤ BoxGap a b := by
  apply le_ciSup (f := fun j => |a.val j - b.val j|) _ i
  refine ⟨ρ + ρ, ?_⟩
  rintro _ ⟨j,rfl⟩
  exact (abs_sub _ _).trans (add_le_add ((a.property j).trans (hδ j))
    ((b.property j).trans (hδ j)))

variable {X : Type*} [MetricSpace X]

/-- For a compatible family of balls with fixed centers and 1-Lipschitz radii,
one can simultaneously choose points in the intersections 1-Lipschitzly. -/
private theorem select_balls {A : Type*} (h : Hyper X) (d : A → A → ℝ)
    (hn : ∀ a b, 0 ≤ d a b) (hs : ∀ a b, d a b = d b a)
    (ht : ∀ a b c, d b c ≤ d a b + d a c)
    (B : Set (X × (A → ℝ)))
    (hp : ∀ a, ∀ c ∈ B, ∀ e ∈ B, dist c.1 e.1 ≤ c.2 a + e.2 a)
    (hl : ∀ a b, ∀ c ∈ B, c.2 b ≤ d a b + c.2 a) :
    ∃ f : A → X, (∀ a, ∀ c ∈ B, dist (f a) c.1 ≤ c.2 a) ∧
      ∀ a b, dist (f a) (f b) ≤ d a b := by
  let G (P : Set (A × X)) : Prop :=
    (∀ u ∈ P, ∀ c ∈ B, dist u.2 c.1 ≤ c.2 u.1) ∧
    ∀ u ∈ P, ∀ v ∈ P, dist u.2 v.2 ≤ d u.1 v.1
  have hz : ∃ M, Maximal G M := by
    apply zorn_subset {P | G P}
    intro S hS hc
    refine ⟨⋃₀ S, ⟨?_,?_⟩, fun _ hP => subset_sUnion_of_mem hP⟩
    · rintro u ⟨P,hP,hu⟩
      exact (show G P from hS hP).1 u hu
    · rintro u ⟨P,hP,hu⟩ v ⟨Q,hQ,hv⟩
      rcases hc.total hP hQ with hpq | hqp
      · exact (show G Q from hS hQ).2 u (hpq hu) v hv
      · exact (show G P from hS hP).2 u hu v (hqp hv)
  obtain ⟨M,hm⟩ := hz
  have total (a : A) : ∃ x, (a,x) ∈ M := by
    let E := (fun u : A × X => (u.2, d a u.1)) '' M
    let F := (fun c : X × (A → ℝ) => (c.1, c.2 a)) '' B
    have mixed (u) (hu : u ∈ M) (c) (hc : c ∈ B) :
        dist u.2 c.1 ≤ d a u.1 + c.2 a :=
      (hm.prop.1 u hu c hc).trans (hl a u.1 c hc)
    obtain ⟨x,hx⟩ := h (E ∪ F) (by
      rintro _ (⟨u,hu,rfl⟩ | ⟨c,hc,rfl⟩) _ (⟨v,hv,rfl⟩ | ⟨e,he,rfl⟩)
      · exact (hm.prop.2 u hu v hv).trans (ht a u.1 v.1)
      · exact mixed u hu e he
      · rw [dist_comm, add_comm]
        exact mixed v hv c hc
      · exact hp a c hc e he)
    have ins : G (insert (a,x) M) := by
      constructor
      · rintro _ (rfl | hu) c hc
        · exact hx _ (Or.inr ⟨c,hc,rfl⟩)
        · exact hm.prop.1 _ hu c hc
      · rintro u (rfl | hu) v (rfl | hv)
        · rw [dist_self]
          exact hn _ _
        · exact hx _ (Or.inl ⟨v,hv,rfl⟩)
        · rw [dist_comm, hs]
          exact hx _ (Or.inl ⟨u,hu,rfl⟩)
        · exact hm.prop.2 _ hu _ hv
    exact ⟨x, hm.2 ins (subset_insert _ _) (mem_insert _ _)⟩
  choose f hf using total
  exact ⟨f, fun a => hm.prop.1 _ (hf a), fun a b => hm.prop.2 _ (hf a) _ (hf b)⟩

/-- Opposite balls with radii adding up to their center distance prescribe
an exact distance to each center. -/
private theorem forced_radius {x y z : X} {r s : ℝ}
    (hx : dist z x ≤ r) (hy : dist z y ≤ s) (hxy : dist x y = r + s) :
    dist z x = r := by
  have ht := dist_triangle x z y
  rw [dist_comm x z, hxy] at ht
  linarith

/-- The two fixed balls put the image on the unit sphere around `o`.
Each opposite pair recovers the corresponding coordinate from one distance. -/
theorem cube_of_pairs (h : Hyper X) (p m : ℕ → X) (o w : X) (δ : ℕ → ℝ) (ρ : ℝ)
    (hδ : ∀ i, 0 < δ i ∧ δ i ≤ ρ)
    (hop : ∀ i, dist (p i) (m i) = 2*ρ)
    (hcross : ∀ i j, i ≠ j → ∀ x ∈ ({p i,m i} : Set X),
      ∀ y ∈ ({p j,m j} : Set X), dist x y ≤ 2*ρ - δ i - δ j)
    (how : dist o w = 4)
    (ho : ∀ i, ∀ x ∈ ({p i,m i} : Set X), dist o x ≤ 1 + ρ - δ i)
    (hw : ∀ i, ∀ x ∈ ({p i,m i} : Set X), dist w x ≤ 3 + ρ - δ i) :
    ∃ f : Box δ → X, (∀ a, dist (f a) o = 1) ∧
      ∀ a b, dist (f a) (f b) = BoxGap a b := by
  have coord (a b : Box δ) := le_BoxGap (fun i => (hδ i).2) a b
  have hn (a b : Box δ) : 0 ≤ BoxGap a b := (abs_nonneg _).trans (coord a b 0)
  have hs (a b : Box δ) : BoxGap a b = BoxGap b a :=
    congrArg iSup (funext fun i => abs_sub_comm (a.val i) (b.val i))
  have ht (a b c : Box δ) : BoxGap b c ≤ BoxGap a b + BoxGap a c := by
    rw [hs a b]
    apply ciSup_le
    intro i
    exact (abs_sub_le (b.val i) (a.val i) (c.val i)).trans
      (add_le_add (coord b a i) (coord a c i))
  let P (i : ℕ) := (p i, fun a : Box δ => ρ + a.val i)
  let M (i : ℕ) := (m i, fun a : Box δ => ρ - a.val i)
  let T := {c | ∃ i, c = P i ∨ c = M i}
  let O : X × (Box δ → ℝ) := (o, fun _ => 1)
  let W : X × (Box δ → ℝ) := (w, fun _ => 3)
  let B := insert O (insert W T)
  have side (a : Box δ) (i : ℕ) (c) (hc : c = P i ∨ c = M i) :
      c.1 ∈ ({p i,m i} : Set X) ∧ ρ - δ i ≤ c.2 a := by
    obtain ⟨hl,hu⟩ := abs_le.mp (a.property i)
    rcases hc with rfl | rfl
    · exact ⟨Or.inl rfl, show ρ - δ i ≤ ρ + a.val i by linarith only [hl]⟩
    · exact ⟨Or.inr rfl, sub_le_sub_left hu ρ⟩
  have pairs (a : Box δ) : ∀ c ∈ T, ∀ e ∈ T, dist c.1 e.1 ≤ c.2 a + e.2 a := by
    rintro c ⟨i,hc⟩ e ⟨j,he⟩
    obtain ⟨hc',hc₀⟩ := side a i c hc
    obtain ⟨he',he₀⟩ := side a j e he
    by_cases hij : i = j
    · subst j
      have h₀ := add_nonneg ((sub_nonneg.mpr (hδ i).2).trans hc₀)
        ((sub_nonneg.mpr (hδ i).2).trans he₀)
      rcases hc with rfl | rfl <;> rcases he with rfl | rfl
      · rwa [dist_self]
      · change dist (p i) (m i) ≤ ρ + a.val i + (ρ - a.val i)
        linarith only [hop i]
      · change dist (m i) (p i) ≤ ρ - a.val i + (ρ + a.val i)
        rw [dist_comm]
        linarith only [hop i]
      · rwa [dist_self]
    · linarith only [hcross i j hij _ hc' _ he', hc₀, he₀]
  have wall (a : Box δ) (c) (hc : c ∈ T) :
      dist o c.1 ≤ 1 + c.2 a ∧ dist w c.1 ≤ 3 + c.2 a := by
    obtain ⟨i,hc⟩ := hc
    obtain ⟨hm,hb⟩ := side a i c hc
    exact ⟨by linarith only [ho i _ hm, hb], by linarith only [hw i _ hm, hb]⟩
  have hp (a : Box δ) : ∀ c ∈ B, ∀ e ∈ B, dist c.1 e.1 ≤ c.2 a + e.2 a := by
    rintro c (rfl | rfl | hc) e (rfl | rfl | he)
    · simp [O]
    · change dist o w ≤ 1 + 3
      linarith only [how]
    · exact (wall a _ he).1
    · change dist w o ≤ 3 + 1
      rw [dist_comm]
      linarith only [how]
    · simp [W]
    · exact (wall a _ he).2
    · rw [dist_comm, add_comm]
      exact (wall a _ hc).1
    · rw [dist_comm, add_comm]
      exact (wall a _ hc).2
    · exact pairs a c hc e he
  have hl (a b : Box δ) : ∀ c ∈ B, c.2 b ≤ BoxGap a b + c.2 a := by
    rintro c (rfl | rfl | ⟨i,rfl | rfl⟩)
    · exact le_add_of_nonneg_left (hn a b)
    · exact le_add_of_nonneg_left (hn a b)
    · change ρ + b.val i ≤ BoxGap a b + (ρ + a.val i)
      linarith only [(abs_sub_le_iff.mp (coord a b i)).2]
    · change ρ - b.val i ≤ BoxGap a b + (ρ - a.val i)
      linarith only [(abs_sub_le_iff.mp (coord a b i)).1]
  obtain ⟨f,hf,hf'⟩ := select_balls h BoxGap hn hs ht B hp hl
  have exactP (a : Box δ) (i : ℕ) : dist (f a) (p i) = ρ + a.val i := by
    apply forced_radius (hf a (P i) (Or.inr (Or.inr ⟨i,Or.inl rfl⟩)))
      (hf a (M i) (Or.inr (Or.inr ⟨i,Or.inr rfl⟩)))
    change dist (p i) (m i) = ρ + a.val i + (ρ - a.val i)
    linarith only [hop i]
  refine ⟨f, ?_, fun a b => le_antisymm (hf' a b) (ciSup_le fun i => ?_)⟩
  · intro a
    apply forced_radius (hf a O (Or.inl rfl)) (hf a W (Or.inr (Or.inl rfl)))
    change dist o w = 1 + 3
    linarith only [how]
  · simpa only [exactP, add_sub_add_left_eq_sub] using abs_dist_sub_le (f a) (f b) (p i)

end Bic
