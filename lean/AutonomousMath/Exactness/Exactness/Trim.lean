import Exactness.Restrict

namespace Exactness
open Classical Finset
noncomputable section

variable {X : Type}

theorem Charge.agree (μ : Charge X) (A B J : Set X) (δ : ℝ)
    (h : 1-δ ≤ μ.mass J) (sub : A ∩ J ⊆ B) :
    μ.mass A ≤ μ.mass B + δ := by
  have eq := μ.add (A ∩ J) (A \ J) (Set.disjoint_left.mpr fun _ ha hb => hb.2 ha.2)
  rw [Set.inter_union_sdiff] at eq
  have l := μ.le_one (J ∪ (A \ J))
  rw [μ.add _ _ Set.disjoint_sdiff_right] at l
  linarith [μ.mono sub]

theorem Row.trim (p : Row X) (x : X) {δ : ℝ} (hd : 0 < δ) :
    ∃ q : Row X, (∃ J : Finset X, ∀ z, z ∉ J → q.weight z = 0) ∧
      (∀ z, z ≠ x → p.weight z = 0 → q.weight z = 0) ∧ Close p q δ ∧ Close q p δ := by
  have lim : Filter.Tendsto (fun J : Finset X => ∑ i ∈ J, p.weight i)
      Filter.atTop (nhds 1) := p.total
  obtain ⟨J,hJ⟩ := (lim.eventually (lt_mem_nhds (show 1-δ < 1 by linarith))).exists
  have h : 1-δ ≤ p.charge.mass J := by rw [p.finite_mass]; exact hJ.le
  let u := fun z => if z ∈ J then z else x
  refine ⟨p.push u,⟨insert x J,?_⟩,?_,?_,?_⟩
  · intro z hz
    apply p.push_zero
    rintro w rfl
    exact (hz (by by_cases hw : w ∈ J <;> simp [u,hw])).elim
  · intro z hne he
    apply p.push_zero
    intro w hw
    by_cases hwj : w ∈ J
    · simpa [show w = z by simpa [u,hwj] using hw] using he
    exact (hne (by simpa [u,hwj] using hw.symm)).elim
  · intro A
    rw [← Row.finite_mass,← Row.finite_mass,Row.push_mass]
    exact p.charge.agree _ _ _ _ h fun z hz => by
      rw [Set.mem_preimage,show u z = z from ite_eq_left hz.2]; exact hz.1
  · intro A
    rw [← Row.finite_mass,← Row.finite_mass,Row.push_mass]
    refine p.charge.agree _ _ _ _ h ?_
    rintro z ⟨hz,hz'⟩
    rwa [Set.mem_preimage,show u z = z from ite_eq_left hz'] at hz

variable (X) [MetricSpace X]
def Exact := ∀ R ε : ℝ, 0 < R → 0 < ε → ∃ S : ℝ, 0 ≤ S ∧ Kernel X R S ε

theorem exact_iff_tests : Exact X ↔
    ∀ R ε : ℝ, 0 < R → 0 < ε → ∃ S : ℝ, 0 ≤ S ∧ Tests X R S ε := by
  constructor <;> intro h R ε hr he <;> obtain ⟨S,hs,k⟩ := h R ε hr he
  · exact ⟨_,by exact mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hs,finite_kernel k⟩
  · exact ⟨_,by exact mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hs,global_kernel k⟩

def Partitions := ∀ R ε : ℝ, 0 < R → 0 < ε →
  ∃ (I : Type) (p : X → Row I) (S : ℝ), 0 ≤ S ∧
    (∀ i x y, (p x).weight i ≠ 0 → (p y).weight i ≠ 0 → dist x y ≤ S) ∧
    ∀ x y, dist x y ≤ R → Close (p x) (p y) ε

theorem exact_iff_partitions : Exact X ↔ Partitions X := by
  constructor
  · intro h R ε hr he
    obtain ⟨S,hs,p,s,b⟩ := h R ε hr he
    refine ⟨X,p,2*S,by linarith,?_,b⟩
    intro i x y hx hy
    linarith [dist_triangle x i y,dist_comm y i,le_of_not_gt (mt (s x i) hx),
      le_of_not_gt (mt (s y i) hy)]
  intro h R ε hr he
  obtain ⟨I,p,S,hs,s,b⟩ := h R ε hr he
  cases isEmpty_or_nonempty X with
  | inl hX => exact ⟨S,hs,isEmptyElim,fun x => isEmptyElim x,fun x => isEmptyElim x⟩
  | inr hX =>
    have aux (i : I) : ∃ y, ∀ x, (p x).weight i ≠ 0 → dist x y ≤ S := by
      by_cases h : ∃ y, (p y).weight i ≠ 0
      · obtain ⟨y,hy⟩ := h
        exact ⟨y,fun x hx => s i x y hx hy⟩
      exact ⟨hX.some,fun x hx => (h ⟨x,hx⟩).elim⟩
    choose u near using aux
    refine ⟨S,hs,fun x => (p x).push u,?_,fun x y hxy => (b x y hxy).push u⟩
    intro x y hy
    apply Row.push_zero
    rintro i rfl
    by_contra hn
    exact hy.not_ge (near i x hn)

end
end Exactness
