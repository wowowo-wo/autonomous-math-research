import RootedBallCounts.Chart
import RootedBallCounts.Net

namespace RootedBallCounts
namespace Distances
open Finset

variable {V W : Type*} (H : Distances W) [Fintype W]

theorem has_near (k : ℕ) (a b c z : W) : ∃ r, H.NearBest k a b c z r := by
  classical
  obtain ⟨x,hx⟩ := H.best_exists k a b c
  obtain ⟨u,hu,h⟩ := exists_min_image (univ.filter (H.Best k a b c)) (H.d z)
    ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  exact ⟨_,⟨u,(mem_filter.mp hu).2,rfl⟩,fun y hy => h _ (mem_filter.mpr ⟨mem_univ _,hy⟩)⟩

noncomputable def atBest (k : ℕ) (a b c z : W) := (H.has_near k a b c z).choose

theorem atBest_eq {k r : ℕ} {a b c z : W} (h : H.NearBest k a b c z r) :
    H.atBest k a b c z = r := by
  obtain ⟨⟨x,hx,ex⟩,mn⟩ := h
  obtain ⟨⟨y,hy,ey⟩,mn'⟩ := (H.has_near k a b c z).choose_spec
  exact le_antisymm ((mn' x hx).trans_eq ex) ((mn y hy).trans_eq ey)

def Hits (s : ℕ) (D : Finset (W → ℕ)) : Prop :=
  ∀ {V : Type} {G : Distances V} (C : Chart G H s)
    {a b c : V} {k R : ℕ} {z : W},
    H.d C.root z ≤ 381*s → R ≤ 300*s+1 →
    (k = 5 ∨ k = 9) → G.d a b ≤ 10*s → G.d a c ≤ 10*s →
    (∀ y, G.Best k a b c y →
      s ≤ 100000 * G.d y a ∧ s ≤ 100000 * G.d y b ∧ s ≤ 100000 * G.d y c) →
    G.NearBest k a b c (C.i z) R → ∃ f ∈ D, f z = R

theorem short_dictionary (geo : H.Geodesic) (s : ℕ) (hs : 10^7 ≤ s) :
    ∃ D : Finset (W → ℕ), D.card ≤ 2 * budget (Fintype.card W) s ^ 4 ∧ H.Hits s D := by
  classical
  let q := budget (Fintype.card W) s
  obtain ⟨P,_,sep,hp⟩ := H.net univ (s/1000000)
  have hp' : P.card ≤ q := H.sparse_budget geo (by omega) sep
  choose r hr using fun p => H.small_sphere p s hs
  let A := fun p => H.sphere p (r p)
  let T := fun p => ({5,9} : Finset ℕ) ×ˢ A p ×ˢ A p ×ˢ A p
  let F := fun w : ℕ × W × W × W => H.atBest w.1 w.2.1 w.2.2.1 w.2.2.2
  refine ⟨(P.biUnion T).image F, ?_, ?_⟩
  · refine card_image_le.trans (card_biUnion_le.trans ?_)
    have bound (p : W) (_ : p ∈ P) : (T p).card ≤ 2 * (q * (q * q)) := by
      have h : (A p).card ≤ q := (hr p).2.2
      simp only [T, card_product]
      exact Nat.mul_le_mul card_le_two (Nat.mul_le_mul h (Nat.mul_le_mul h h))
    refine (sum_le_sum bound).trans ?_
    rw [sum_const, smul_eq_mul]
    refine (Nat.mul_le_mul_right _ hp').trans ?_
    change q * _ ≤ 2 * q ^ 4
    simp [pow_succ, Nat.mul_comm, Nat.mul_left_comm]
  · intro V G C a b c k R z hz hR hk hab hac far near
    have cover (x : W) : ∃ p ∈ P, 1000000 * H.d p x ≤ s := by
      obtain ⟨p,h,e⟩ := hp x (mem_univ _)
      exact ⟨p,h,by omega⟩
    obtain ⟨p,h,u,v,w,hu,hv,hw,hn⟩ := C.dictionary geo hs P cover r
      (fun p _ => ⟨(hr p).1,(hr p).2.1⟩) hz hR hk hab hac far near
    refine ⟨H.atBest k u v w, mem_image.mpr ⟨(k,u,v,w),?_,rfl⟩,H.atBest_eq hn⟩
    apply mem_biUnion.mpr
    exact ⟨p,h,by simp [T,A,sphere,hk,hu,hv,hw]⟩

end Distances
end RootedBallCounts
