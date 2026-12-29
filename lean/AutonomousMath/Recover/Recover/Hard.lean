import Recover.Normalize
import Recover.Scale
import Recover.Tape

/-! # A finite family difficult even to approximate -/
namespace Recover
open Grid Finset
open scoped Classical

def Bounded {X : Type} (K S : ℕ) (d : Table X) : Prop :=
  Metric d ∧ edges d ≤ K ∧ size d ≤ S ∧ (∀ x y, d x y ≤ 1) ∧
    (∃ x y, d x y = 1) ∧
    ∀ x y, x ≠ y → ∃ k : ℕ, 1 ≤ k ∧ k ≤ 6 ∧ d x y = k / 6

def Hard (n K S : ℕ) : Prop :=
  ∃ (X : Type) (_ : Fintype X), Fintype.card X = n ∧ ∃ F : Finset (Table X),
    (∀ d ∈ F, Bounded K S d) ∧
    ∀ p : Protocol X, (∀ d ∈ F, 2/3 ≤ p.success d (1/12)) →
      ∃ d ∈ F, min ((n:ℝ)^2) (Real.sqrt ((n:ℝ)*K*S))/100000 ≤ p.expected d

theorem hard_family {n K S h f p m : ℕ} (dim : Dimensions n K S h f p m)
    (small : ∀ u : Secret h f p, ∃ k ≤ K, Realized (padded m u) k) :
    Hard n K S := by
  let D (u : Secret h f p) : Table (Padded h f p m) := fun x y => padded m u x y / 6
  refine ⟨Padded h f p m,inferInstance,dim.padded_size,univ.image D,?_,?_⟩
  · intro d hd
    obtain ⟨u,_,rfl⟩ := mem_image.mp hd
    obtain ⟨k,le,host⟩ := small u
    obtain ⟨hi,eq⟩ := normalized_diameter m dim.blocks u
    exact ⟨(padded_metric m u).div (by norm_num),
      (edges_le (host.div (by norm_num : (0:ℝ)<6))).trans le,
      (size_le ((extended_cert m u).div (by norm_num : (0:ℝ)<6))).trans (dim.cert_bound u),
      hi,eq,fun _ _ he => normalized_spectrum m u he⟩
  intro q good
  have : Nonempty (Fin p) := ⟨⟨0,by have := dim.choices; omega⟩⟩
  obtain ⟨u,c⟩ := Protocol.lower (padded (h := h) (f := f) (p := p) m) padded_gap
    padded_test q (fun u => good (D u) (mem_image_of_mem _ (mem_univ u)))
  exact ⟨D u,mem_image_of_mem _ (mem_univ u),dim.compare.trans c⟩

end Recover
