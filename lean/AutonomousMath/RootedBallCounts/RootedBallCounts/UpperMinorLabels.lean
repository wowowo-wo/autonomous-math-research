import RootedBallCounts.UpperMinorParts
import RootedBallCounts.UpperCuts

/-! Counting and relabeling the parts. A piece without a crossing edge
contains its entire connected component. -/
namespace RootedBallCounts.Pieces
open Finset SimpleGraph
noncomputable section
open scoped Classical
variable {V I : Type*} [Fintype V] {G : SimpleGraph V} {R b : ℕ}

def substantial (G : SimpleGraph V) (R : ℕ) :=
  ∀ x, R ≤ (univ.filter fun y => G.Reachable x y).card

theorem label_bound (p : V → I) (big : substantial G R) (rp : 0 < R) :
    (univ.image p).card ≤ (cut G p).card + Fintype.card V / R := by
  let S := univ.image p
  let T := (cut G p).image fun e => p e.1
  have each (i : I) (hi : i ∈ S \ T) : R ≤ (univ.filter fun x => p x = i).card := by
    obtain ⟨here,absent⟩ := mem_sdiff.mp hi
    obtain ⟨x,_,hx⟩ := mem_image.mp here
    refine (big x).trans (card_le_card ?_)
    intro y hy
    have reach := (mem_filter.mp hy).2
    rw [reachable_eq_reflTransGen] at reach
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    clear hy
    induction reach with
    | refl => exact hx
    | @tail a b _ adj ih =>
      by_contra ne
      have diff : p a ≠ p b := fun h => ne (h.symm.trans ih)
      exact absent (mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_univ _,adj,diff⟩,ih⟩)
  have h := sum_le_sum each
  rw [sum_const, smul_eq_mul, sum_card_fiberwise_eq_card_filter univ (S \ T) p] at h
  have count : (S \ T).card ≤ Fintype.card V / R :=
    (Nat.le_div_iff_mul_le rp).mpr (h.trans (card_le_univ _))
  have ht : T.card ≤ (cut G p).card := card_image_le
  have sub : S ⊆ T ∪ (S \ T) := by
    intro i hi
    by_cases t : i ∈ T
    · exact mem_union.mpr (Or.inl t)
    · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨hi,t⟩))
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add ht count))

theorem relabel [Nonempty V] (p : Partition G I R) (cap : (univ.image p.part).card ≤ b) :
    ∃ t : Partition G (Fin b) R, cut G t.part = cut G p.part := by
  let S := univ.image p.part
  let e : S ↪ Fin b := S.equivFin.toEmbedding.trans (Fin.castLEEmb cap)
  let v : V → S := fun x => ⟨p.part x,mem_image_of_mem _ (mem_univ _)⟩
  let f := fun x => e (v x)
  let center := Function.extend e (fun i : S => p.center i.val) (fun _ => Classical.arbitrary V)
  have eq (x y : V) : f x = f y ↔ p.part x = p.part y :=
    ⟨fun h => congrArg Subtype.val (e.injective h),fun h => congrArg e (Subtype.ext h)⟩
  have rad (x : V) : x ∈ sphereBall G (center (f x)) R := by
    have h : center (f x) = p.center (p.part x) := e.injective.extend_apply _ _ (v x)
    rw [h]
    exact p.radius x
  have conn (x y : V) (h : f x = f y) : Relation.ReflTransGen (Inside G.Adj f) x y :=
    Relation.ReflTransGen.mono
      (show Inside G.Adj p.part ≤ Inside G.Adj f from fun a b hab =>
        ⟨hab.1,(eq a b).mpr hab.2⟩) x y (p.connected x y ((eq x y).mp h))
  refine ⟨⟨f,center,rad,conn⟩,?_⟩
  change cut G f = cut G p.part
  ext i
  simp [cut,eq]

end
end RootedBallCounts.Pieces
