import Decision
import Sorting

namespace Cooling65.Packing
-- c is the last time on the left (open endpoint if e=1).
def axis (c e : Nat) := 2*c+1-e
def LeftTime (c e r : Nat) := c+1-e-r
def RightTime (c r : Nat) := c+r

theorem leftFloor (c e r : Nat) (bit : e≤1) (pos : r>0) (bd : r+e ≤ c+1) :
    floorAt (axis c e) (LeftTime c e r) = r+e := by
  unfold floorAt axis LeftTime; omega

theorem rightFloor (c e r : Nat) (bit : e≤1) (pos : r>0) :
    floorAt (axis c e) (RightTime c r) = r+e := by
  unfold floorAt axis RightTime; omega

-- A job stores counts and largest ranks, not the individual inner ranks.
-- k copies of terminal time h are reserved for this arm.
def charge (c e h k : Nat) (A : Job) : Nat :=
  if k=0 then price e A
  else if A.l.w=0 then floorAt (axis c e) h + (A.r.w+k-1)
  else CostRaw (axis c e) (LeftTime c e A.l.stop) h (A.l.w+A.r.w+k)
where
  CostRaw (u lo hi size : Nat) :=
    delta lo hi + (size-1) + min (floorAt u lo) (floorAt u hi)

theorem charge_mono (c e h k : Nat) (endpt : c≤h)
    (a b : Job) (earlier : Shift a b) : charge c e h k b ≤ charge c e h k a := by
  have eq := earlier.1.1
  have eq' := earlier.2.1
  have le := earlier.1.2
  by_cases zero : k=0
  · simpa only [charge,zero,ite_true] using priceEarlier e earlier
  simp only [charge,ite_eq_right zero,eq,eq']
  split
  · exact Nat.le_refl _
  · next pos =>
    have first : LeftTime c e a.l.stop ≤ LeftTime c e b.l.stop := by
      unfold LeftTime Seg.stop; omega
    have last : LeftTime c e b.l.stop ≤ h := by unfold LeftTime Seg.stop; omega
    have lip := lipschitz (axis c e) (LeftTime c e b.l.stop) (LeftTime c e a.l.stop)
    unfold charge.CostRaw delta at *
    omega

structure Summary (c e h k : Nat) (A : Job) (I : List Nat) (t : Nat → Nat) : Prop where
  bit : e≤1
  endpt : c≤h
  bound : A.l.stop+e≤c+1
  card : I.length=A.l.w+A.r.w+k
  left : ∀ nz : I≠[], A.l.w>0 → t (I.min nz) = LeftTime c e A.l.stop
  right : ∀ nz : I≠[], k=0 → A.r.w>0 → t (I.max nz)=RightTime c A.r.stop
  marks : ∀ nz : I≠[], k>0 → t (I.max nz)=h
  justLeft : ∀ nz : I≠[], A.r.w=0 → k=0 → t (I.max nz) ≤ c
  justRight : ∀ nz : I≠[], A.l.w=0 → c≤t (I.min nz)

-- For an odd cut e=0, an entirely right-hand interval must start
-- strictly after c. This side condition is part of the interpretation.
theorem numerical {c e h k : Nat} {A : Job} {I : List Nat} {t : Nat → Nat}
    (s : Summary c e h k A I t) (mono : ∀ i j, i<j → t i≤t j)
    (right0 : ∀ nz : I≠[], A.l.w=0 → e=0 → c<t (I.min nz)) :
    Required (axis c e) t I = charge c e h k A := by
  obtain ⟨bit,endpt,bound,card,l,r,m,jl,jr⟩ := s
  unfold Required
  split
  · next empty =>
    subst I; simp only [List.length_nil] at card
    simp [charge,price,show k=0 by omega,show A.l.w=0 by omega,show A.r.w=0 by omega]
  · next nz =>
    have len : I.length>0 := List.length_pos_iff.mpr nz
    have ord : t (I.min nz) ≤ t (I.max nz) := by
      have le : I.min nz ≤ I.max nz := List.min_le_of_mem (List.max_mem nz)
      by_cases eq : I.min nz=I.max nz
      · rw [eq]; omega
      exact mono _ _ (by omega)
    have bd : A.l.stop=A.l.x+A.l.w := rfl
    have bd' : A.r.stop=A.r.x+A.r.w := rfl
    by_cases zero : A.l.w=0
    · have u := jr nz zero
      have v := right0 nz zero
      have a : floorAt (axis c e) (t (I.min nz)) = t (I.min nz)-c+e := by
        unfold floorAt axis; omega
      have b : floorAt (axis c e) (t (I.max nz)) = t (I.max nz)-c+e := by
        unfold floorAt axis; omega
      by_cases nomarks : k=0
      · have tmax := r nz nomarks (by omega)
        have pos : A.r.w≠0 := by omega
        simp only [Cost,charge,price,zero,nomarks,ite_true,ite_eq_right pos]
        unfold RightTime at tmax
        unfold delta; omega
      have tmax := m nz (by omega)
      simp only [charge,ite_eq_right nomarks,zero,ite_true,Cost]
      rw [← tmax]; unfold delta; omega
    have tmin := l nz (by omega)
    have a := leftFloor c e A.l.stop bit (by omega) bound
    by_cases nomarks : k=0
    · simp only [Cost,charge,price,nomarks,ite_true,ite_eq_right zero]
      split
      · next rightEmpty =>
        have u := jl nz rightEmpty nomarks
        have b : floorAt (axis c e) (t (I.max nz)) = c+1-t (I.max nz) := by
          unfold floorAt axis; omega
        rw [tmin,a,b]
        unfold LeftTime at tmin
        unfold delta LeftTime; omega
      · next rightUsed =>
        have tmax := r nz nomarks (by omega)
        have b := rightFloor c e A.r.stop bit (by omega)
        rw [tmin,a,tmax,b]
        unfold LeftTime RightTime delta; omega
    simp only [charge,ite_eq_right nomarks,ite_eq_right zero,Cost,charge.CostRaw]
    rw [tmin,m nz (by omega),card]

theorem arm_iff {c e h k L : Nat} {A : Job} {I : List Nat} {t : Nat → Nat}
    (s : Summary c e h k A I t) (mono : ∀ i j, i<j → t i≤t j)
    (right0 : ∀ nz : I≠[], A.l.w=0 → e=0 → c<t (I.min nz)) (nd : I.Nodup) :
    (∃ d, Layout (axis c e) t I L d) ↔ charge c e h k A ≤ L := by
  rw [feasible _ _ _ _ mono nd,numerical s mono right0]

#print axioms arm_iff
#print axioms charge_mono
end Cooling65.Packing

