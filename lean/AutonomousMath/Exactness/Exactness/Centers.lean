import Exactness.Envelope

namespace Exactness
open Classical Finset
variable {X : Type} [MetricSpace X]

theorem centers {Y : Type} {R S a : ℝ} (p : X → Row X) (u : X → Row Y) (fp : ∀ x, (p x).Finite)
    (fu : ∀ x, (u x).Finite)
    (sp : ∀ x z, S < dist x z → (p x).weight z = 0)
    (bp : ∀ y x, dist y x ≤ R → Close (p y) (p x) (1/8))
    (bu : ∀ z x, dist z x ≤ S → Close (u z) (u x) (3*a/16)) :
    ∃ m : X → Y → ℝ, (∀ x i, 0 ≤ m x i) ∧
      (∀ x, ∃ J : Finset Y, ∀ i, i ∉ J → m x i = 0) ∧
      (∀ x i, ∃ z, dist x z ≤ S ∧ m x i = (u z).weight i) ∧
      ∀ x, ∃ e : Y → ℝ, (∀ i, 0 ≤ e i) ∧ (∀ I : Finset Y, ∑ i ∈ I, e i ≤ a) ∧
        ∀ y, dist x y ≤ R → ∀ i, |m y i - (u x).weight i| ≤ e i := by
  choose m pos witness lo hi using fun x i =>
    (p x).median (fp x) (fun z => (u z).weight i) (fun z => (u z).pos i)
  refine ⟨m,pos,?_,?_,?_⟩
  · choose J hj using fun z => (show ∃ J : Finset Y, ∀ i, i ∉ J → (u z).weight i = 0 from fu z)
    intro x
    obtain ⟨I,hI⟩ := fp x
    refine ⟨I.biUnion J,?_⟩
    intro i hn
    by_contra h
    obtain ⟨z,hz,hi⟩ := witness x i
    exact hn (mem_biUnion.mpr ⟨z,Classical.byContradiction fun l => hz (hI z l),
      Classical.byContradiction fun l => h (hi.trans (hj z i l))⟩)
  · intro x i
    obtain ⟨z,hz,hi⟩ := witness x i
    exact ⟨z,le_of_not_gt (mt (sp x z) hz),hi⟩
  intro x
  obtain ⟨e,he,ee,b⟩ := envelope u (p x) (u x) (fp x) a fun z hz =>
    bu z x (by rw [dist_comm]; exact le_of_not_gt (mt (sp x z) hz))
  exact ⟨e,he,ee,fun y hy i => b (p y) (bp y x (by rwa [dist_comm])) i _ (lo y i) (hi y i)⟩

end Exactness
