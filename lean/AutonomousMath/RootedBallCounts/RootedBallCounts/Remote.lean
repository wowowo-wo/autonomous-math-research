import RootedBallCounts.Packing
import RootedBallCounts.Ramsey

namespace RootedBallCounts
namespace Distances
open Finset
variable {V : Type*} (G : Distances V)

/-- Every integer position on some geodesic is realized. -/
def Geodesic : Prop :=
  ∀ a b : V, ∀ n ≤ G.d a b, ∃ x, G.d a x = n ∧ G.d a b = n + G.d x b

private theorem interval {s x y k : ℕ} (hs : 0 < s)
    (hx : s ≤ x) (ex : 100000*x/s = k) (ey : 100000*y/s = k) :
    100000*y ≤ 100001*x := by
  have a := Nat.div_mul_le_self (100000*x) s
  have c := Nat.mod_add_div (100000*y) s
  have b := Nat.mod_lt (100000*y) hs
  rw [ex, Nat.mul_comm k] at a
  rw [ey] at c
  omega

/-- A uniform cardinality bound independent of graph order and radius. -/
theorem packing [Fintype V] (geo : G.Geodesic) (s : ℕ) (hs : 10^7 ≤ s)
    (S : Finset V) (rem : ∀ p ∈ S, G.Remote s p)
    (diam : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → s ≤ G.d p q ∧ G.d p q ≤ 6*s) :
    S.card ≤ starBound 600001 (600001*3+1) := by
  classical
  by_contra! large
  let d (p q : V) := min (100000*G.d p q / s) 600000
  obtain ⟨T, sub, card, k, pairs⟩ := four_same 600001 d
    (fun p q => Nat.lt_succ_of_le (min_le_right _ _))
    (fun p q => by unfold d; rw [G.symm]) S large
  let E := (T ×ˢ T).filter fun z => z.1 ≠ z.2
  have info (x y : V) (h : (x,y) ∈ E) :
      s ≤ G.d x y ∧ G.d x y ≤ 6*s ∧ 100000*G.d x y / s = k := by
    simp only [E, mem_filter, mem_product] at h
    obtain ⟨⟨hx,hy⟩,ne⟩ := h
    obtain ⟨lo,hi⟩ := diam x (sub hx) y (sub hy) ne
    have eq := pairs x hx y hy ne
    unfold d at eq
    rw [min_eq_left (by apply Nat.le_of_lt_succ; exact (Nat.div_lt_iff_lt_mul
      (by omega : 0 < s)).mpr (by omega))] at eq
    exact ⟨lo,hi,eq⟩
  obtain ⟨p,hp,b,hb,c,hc,e,he,pb,pc,pe,bc,be,ce⟩ := three_lt_card.mp card
  have mem {x y : V} (hx : x ∈ T) (hy : y ∈ T) (ne : x ≠ y) : (x,y) ∈ E :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,ne⟩
  obtain ⟨⟨i,j⟩, hij, least⟩ := exists_min_image E (fun q => G.d q.1 q.2)
    ⟨(p,b), mem hp hb pb⟩
  obtain ⟨lo,hi,eq⟩ := info i j hij
  let L := G.d i j
  let t := L / 10
  have lower (x y : V) (h : (x,y) ∈ E) : L ≤ G.d x y := least (x,y) h
  have arm (y : V) (h : (p,y) ∈ E) : ∃ u, G.Arm p L t y u := by
    have l := lower p y h
    obtain ⟨u, hu, h'⟩ := geo p y t (by unfold t; omega)
    exact ⟨u, l, interval (by omega : 0 < s) lo eq (info p y h).2.2, hu, h'⟩
  obtain ⟨u,hu⟩ := arm b (mem hp hb pb)
  obtain ⟨v,hv⟩ := arm c (mem hp hc pc)
  obtain ⟨w,hw⟩ := arm e (mem hp he pe)
  have dist (x y : V) (h : (x,y) ∈ E) : L ≤ G.d x y ∧ G.d x y ≤ 6*s :=
    ⟨lower x y h, (info x y h).2.1⟩
  exact (rem p (sub hp)).no_quad lo hi (by unfold t L; omega) (by unfold t L; omega)
    hu hv hw (dist b c (mem hb hc bc)) (dist b e (mem hb he be)) (dist c e (mem hc he ce))

end Distances
end RootedBallCounts
