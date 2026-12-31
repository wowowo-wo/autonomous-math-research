import Rips.NetFamily

namespace Rips.NetFamily
open Classical Finset
noncomputable section
variable {X : Type} [Fintype X] [MetricSpace X] {m : ℕ} {r : Fin m → ℝ}
  (D : NetFamily X r)

def stays (i : Fin m) (x : X) := ∃ j : Fin m, i.val + 5 ≤ j.val ∧ x ∈ D.N j

def lost := (univ : Finset (X × Fin m)).filter fun p =>
  p.1 ∈ D.N p.2 ∧ ¬D.stays p.2 p.1

theorem lost_bound : D.lost.card ≤ 5 * Fintype.card X := by
  let code : X × Fin m → X × Fin 5 := fun p => (p.1,⟨p.2.val % 5,by omega⟩)
  have inj : Set.InjOn code D.lost := by
    rintro ⟨x,i⟩ hi ⟨y,j⟩ hj e
    obtain ⟨ei,ni⟩ := (mem_filter.mp hi).2
    obtain ⟨ej,nj⟩ := (mem_filter.mp hj).2
    have h : x = y := congrArg Prod.fst e
    subst y
    have em : i.val % 5 = j.val % 5 := congrArg (fun z => z.2.val) e
    have a : ¬i.val + 5 ≤ j.val := fun b => ni ⟨j,b,ej⟩
    have b : ¬j.val + 5 ≤ i.val := fun c => nj ⟨i,c,ei⟩
    rw [show i = j by omega]
  rw [← card_image_of_injOn inj]
  simpa [Nat.mul_comm] using card_le_univ (D.lost.image code)

def close (p : X × Fin m) (z : X) :=
  D.stays p.2 z ∧ 8 * dist p.1 z ≤ 10 * r p.2

def buddy (p : X × Fin m) : X × Fin m :=
  (if h : ∃ z, D.close p z then h.choose else p.1,p.2)

def charges := D.lost ∪ D.lost.image D.buddy

theorem charges_bound : D.charges.card ≤ 10 * Fintype.card X := by
  have a := card_union_le D.lost (D.lost.image D.buddy)
  have b : (D.lost.image D.buddy).card ≤ D.lost.card := card_image_le
  unfold charges
  have := D.lost_bound
  omega

variable (pos : ∀ i, 0 < r i) (grow : ∀ i j, i < j → 2 * r i ≤ r j)
include pos grow

omit [Fintype X] in
private theorem unique_close (p : X × Fin m) (x y : X) (hx : D.close p x) (hy : D.close p y) :
    x = y := by
  obtain ⟨⟨j,hj,xj⟩,ex⟩ := hx
  obtain ⟨⟨k,hk,yk⟩,ey⟩ := hy
  let i := p.2
  let l : Fin m := ⟨i.val+5,by unfold i; omega⟩
  let a : Fin m := ⟨i.val+1,by unfold i; omega⟩
  let b : Fin m := ⟨i.val+2,by unfold i; omega⟩
  let c : Fin m := ⟨i.val+3,by unfold i; omega⟩
  let d : Fin m := ⟨i.val+4,by unfold i; omega⟩
  have gl : 32 * r p.2 ≤ r l := by
    change 32 * r i ≤ _
    linarith only [grow i a (by exact Nat.lt_succ_self _),grow a b (by exact Nat.lt_succ_self _),grow b c (by exact Nat.lt_succ_self _),
      grow c d (by exact Nat.lt_succ_self _),grow d l (by exact Nat.lt_succ_self _)]
  by_contra h
  have sep := D.far l x (D.nested l j hj xj) y (D.nested l k hk yk) h
  rw [dist_comm p.1 x] at ex
  linarith only [sep,ex,ey,gl,dist_triangle x p.1 y,pos p.2]

theorem listed (i : Fin m) (x y : X) (hx : x ∈ D.N i) (hy : y ∈ D.N i)
    (ne : x ≠ y) (near : 8 * dist x y ≤ 10 * r i) : (x,i) ∈ D.charges := by
  by_cases h : D.stays i x
  · have cx : D.close (y,i) x := ⟨h,by simpa [dist_comm] using near⟩
    have n : ¬D.stays i y := fun e => ne (D.unique_close pos grow (y,i) x y cx
      ⟨e,by simp; linarith [pos i]⟩)
    have ly : (y,i) ∈ D.lost := mem_filter.mpr ⟨mem_univ _,hy,n⟩
    have e : ∃ z, D.close (y,i) z := ⟨x,cx⟩
    apply mem_union_right
    apply mem_image.mpr
    refine ⟨(y,i),ly,?_⟩
    unfold buddy
    rw [dite_eq_left e,D.unique_close pos grow _ _ _ e.choose_spec cx]
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hx,h⟩)
end
end Rips.NetFamily
