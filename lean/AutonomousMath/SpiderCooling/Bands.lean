import Frontier
namespace Cooling65.Packing
open Cooling63

-- Recover a centred cut or an odd halfway cut from actual play.
-- Positive h excludes the case of two identical terminal times alone.
theorem canonical (S : Spider) (q : Nat) (big : 3≤q) (f : Nat → Point S)
    (play : Plays (Cooling65.Near S) q f) :
    ∃ c e, c≤q-2 ∧ e≤1 ∧
      (∀ i, i<q → (A S (f i)=0 ↔ (e=1 ∧ stamp q i=c)) ∨
        (e=1 ∧ stamp q i=c ∧ i≥q-2 ∧ A S (f i)≠0)) ∧
      ∀ i, i<q → 0<A S (f i) → floorAt (axis c e) (stamp q i) ≤ X S (f i) := by
  have w := (plays_iff (metric S) q f).mp play
  obtain ⟨u,_,cut⟩ := Cooling65.cut S q w
  by_cases marked : ∃ j, j<q ∧ A S (f j)=0
  · obtain ⟨j,jq,hj⟩ := marked
    have mark := (cut j jq).1 hj
    refine ⟨stamp q j,1,by unfold stamp;omega,by omega,?_,?_⟩
    · intro i iq
      by_cases center : A S (f i)=0
      · have := (cut i iq).1 center
        left; omega
      by_cases eq : stamp q i=stamp q j
      · have ne : i≠j := by intro e; subst i; contradiction
        right
        unfold stamp at *
        omega
      left; omega
    intro i iq pos
    rw [show axis (stamp q j) 1=u by unfold axis;omega]
    exact (cut i iq).2 pos
  have pos (i : Nat) (iq : i<q) : 0<A S (f i) := by
    have : A S (f i)≠0 := fun e => marked ⟨i,iq,e⟩
    omega
  let c := min ((u-1)/2) (q-3)
  refine ⟨c,0,by unfold c;omega,by omega,?_,?_⟩
  · intro i iq; have := pos i iq; left; omega
  intro i iq pi
  have h := (floor_iff _ _ _).mp ((cut i iq).2 pi)
  have v := valid S (f i)
  unfold Valid at v
  rw [floor_iff]
  unfold axis c stamp at *
  omega

theorem rows (q c e i : Nat) (bit : e≤1) (_small : i<q-2)
    (away : ¬(e=1 ∧ stamp q i=c)) :
    (∃ j, 0<j ∧ j+e≤c+1 ∧ stamp q i=LeftTime c e j ∧ floorAt (axis c e) (stamp q i)=j+e)
    ∨ (∃ j, 0<j ∧ stamp q i=RightTime c j ∧ floorAt (axis c e) (stamp q i)=j+e) := by
  by_cases le : stamp q i≤c
  · left
    let j := c+1-e-stamp q i
    have pos : j>0 := by unfold j;omega
    have bd : j+e≤c+1 := by unfold j;omega
    have eq : stamp q i=LeftTime c e j := by unfold LeftTime j;omega
    exact ⟨j,pos,bd,eq,by rw [eq];exact leftFloor _ _ _ bit pos bd⟩
  right
  let j := stamp q i-c
  have pos : j>0 := by unfold j;omega
  have eq : stamp q i=RightTime c j := by unfold RightTime j;omega
  exact ⟨j,pos,eq,by rw [eq];exact rightFloor _ _ _ bit pos⟩

#print axioms canonical
#print axioms rows
end Cooling65.Packing

