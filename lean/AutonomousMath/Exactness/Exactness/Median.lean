import Exactness.Restrict

namespace Exactness
open Classical Finset
noncomputable section

variable {X : Type}

def Row.Finite (p : Row X) := ∃ J : Finset X, ∀ z, z ∉ J → p.weight z = 0

theorem Row.sum_eq (p : Row X) (J : Finset X) (h : ∀ z, z ∉ J → p.weight z = 0) :
    ∑ z ∈ J, p.weight z = 1 :=
  (p.finite_mass J).symm.trans (p.full J h)

private theorem heavy_point (p : Row X) (J : Finset X)
    (h : ∀ z, z ∉ J → p.weight z = 0) (f : X → ℝ) (A : Set X)
    (ha : 1/2 ≤ p.charge.mass A) :
    ∃ x ∈ J, x ∈ A ∧ 1/2 ≤ p.charge.mass {z | f z ≤ f x} := by
  have ne : (J.filter (· ∈ A)).Nonempty := by
    by_contra bad
    have full := p.full Aᶜ fun z hz => h z fun hj =>
      bad ⟨z,mem_filter.mpr ⟨hj,by simpa using hz⟩⟩
    have zero := p.charge.off full (disjoint_compl_left)
    linarith
  obtain ⟨x,hx,mx⟩ := exists_max_image _ f ne
  obtain ⟨hj,ha'⟩ := mem_filter.mp hx
  refine ⟨x,hj,ha',?_⟩
  let B := {z | f z ≤ f x}
  have full : p.charge.mass (A \ B)ᶜ = 1 := by
    apply p.full
    intro z hz
    have hz' : z ∈ A \ B := by simpa using hz
    exact h z fun hJ => hz'.2 (mx z (mem_filter.mpr ⟨hJ,hz'.1⟩))
  have zero : p.charge.mass (A \ B) = 0 := p.charge.off full disjoint_compl_left
  have le := p.charge.mono (Set.subset_union_right (s := B) (t := A))
  rw [p.charge.incr,zero,add_zero] at le
  exact ha.trans le

theorem Row.median (p : Row X) (hp : p.Finite) (f : X → ℝ) (hf : ∀ z, 0 ≤ f z) :
    ∃ m : ℝ, 0 ≤ m ∧ (∃ x, p.weight x ≠ 0 ∧ m = f x) ∧ 1/2 ≤ p.charge.mass {z | f z ≤ m} ∧
      1/2 ≤ p.charge.mass {z | m ≤ f z} := by
  obtain ⟨K,hk⟩ := hp
  let J := K.filter fun x => p.weight x ≠ 0
  have h (z) (hz : z ∉ J) : p.weight z = 0 := by
    by_contra hn
    exact hz (mem_filter.mpr ⟨Classical.byContradiction fun u => hn (hk z u),hn⟩)
  let H := J.filter fun x => 1/2 ≤ p.charge.mass {z | f z ≤ f x}
  obtain ⟨a,ha,_,he⟩ := heavy_point p J h f Set.univ (by rw [p.charge.all]; norm_num)
  obtain ⟨x,hx,mn⟩ := H.exists_min_image f ⟨a,mem_filter.mpr ⟨ha,he⟩⟩
  refine ⟨f x,hf x,⟨x,(mem_filter.mp (mem_filter.mp hx).1).2,rfl⟩,(mem_filter.mp hx).2,?_⟩
  let A := {z | f x ≤ f z}
  have eq := p.charge.add A Aᶜ disjoint_compl_right
  rw [Set.union_compl_self,p.charge.all] at eq
  change 1/2 ≤ p.charge.mass A
  by_contra bad
  obtain ⟨y,hy,lt,high⟩ := heavy_point p J h f Aᶜ (by linarith)
  exact lt (mn y (mem_filter.mpr ⟨hy,high⟩))

end
end Exactness
