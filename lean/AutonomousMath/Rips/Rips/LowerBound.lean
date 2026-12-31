import Rips.Pad
import Rips.RankBound
import Rips.Approximation

namespace Rips.Lower
open Classical Finset
noncomputable section

theorem vr_iff {X : Type} [Fintype X] [MetricSpace X] (l : Finset X) (t : ℝ) :
    l ∈ vr X t ↔ l.Nonempty ∧ ∀ x ∈ l, ∀ y ∈ l, dist x y ≤ t := by
  simp only [vr,mem_filter,mem_univ,true_and]

theorem intrinsic_iff {X : Type} [Fintype X] [MetricSpace X] (l : Finset X) (t : ℝ) :
    l ∈ intrinsic X t ↔ l.Nonempty ∧ ∃ x : X, ∀ y ∈ l, dist y x ≤ t := by
  simp only [intrinsic,mem_filter,mem_univ,true_and]

variable {X : Type} [LinearOrder X]

def tuples (A : Finset (Finset X)) (l : List X) : Prop :=
  l.Pairwise (· < ·) ∧ (l = [] ∨ l.toFinset ∈ A)

theorem tuples_mono {A B : Finset (Finset X)} (h : A ⊆ B) (l : List X) :
    tuples A l → tuples B l := And.imp_right (Or.imp_right (fun a => h a))

variable [Fintype X] [MetricSpace X]

theorem small_vr (l : List X) (h : small 1 l) (ho : l.Pairwise (· < ·)) : tuples (vr X 1) l := by
  refine ⟨ho,?_⟩
  by_cases e : l = []
  · exact Or.inl e
  apply Or.inr
  refine (vr_iff _ _).mpr ⟨?_,?_⟩
  · cases l with
    | nil => contradiction
    | cons x xs => exact ⟨x,by simp⟩
  intro x hx y hy
  exact h x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy)

theorem intrinsic_small (s : ℝ) (l : List X) (h : tuples (intrinsic X s) l) :
    small (2*s) l := by
  rcases h.2 with rfl|h
  · simp [small]
  obtain ⟨_,z,hz⟩ := (intrinsic_iff _ _).mp h
  intro x hx y hy
  rw [two_mul]
  apply (dist_triangle x z y).trans
  rw [dist_comm z y]
  exact add_le_add (hz x (List.mem_toFinset.mpr hx)) (hz y (List.mem_toFinset.mpr hy))

def Obstruction (q M : ℕ) (S T : Finset (Finset X)) : Prop :=
  S ⊆ T ∧ ∀ (K : Type) [Field K] (h : S ⊆ T),
    (M : Cardinal) ≤ Module.rank K (LinearMap.range (restrictH K q (tuples_mono h))) ∧
    ∀ (V : Type) [AddCommGroup V] [Module K V] [Module.Finite K V]
      (a : Cohom K q (tuples T) →ₗ[K] V) (b : V →ₗ[K] Cohom K q (tuples S)),
      b.comp a = restrictH K q (tuples_mono h) → M ≤ Module.finrank K V

theorem lower_bound (n d s : ℕ) (hs : 1 ≤ s) (hn : 2*(4*(d+1)+1)^(6*s) < n)
    (q : ℕ) (hq : 1 ≤ q) (N : ℕ) (hN : n^q ≤ N) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : MetricSpace Y) (_ : LinearOrder Y), Fintype.card Y = N ∧
      ∀ S T : Finset (Finset Y), vr Y 1 ⊆ S → S ⊆ T → T ⊆ intrinsic Y s →
        Obstruction q ((d*n)^q) S T := by
  obtain ⟨Y,I,fy,fi,m,ord,hcard,hI,H⟩ := padded n d s hs hn q hq N hN
  refine ⟨Y,fy,m,ord,hcard,?_⟩
  intro S T lo sub hi
  rw [← hI]
  refine ⟨sub,?_⟩
  intro K inst e
  obtain ⟨P⟩ := H K
  have a := fun l h ho => tuples_mono lo l (small_vr l h ho)
  have b := fun l h => intrinsic_small s l (tuples_mono hi l h)
  exact ⟨P.rank_bound a b (tuples_mono e),
    fun _ _ _ _ => P.factor_bound a b (tuples_mono e)⟩

end
end Rips.Lower
