import Bands
namespace Cooling65.Packing

def backIndex (n i : Nat) := n-1-i

theorem reversed (n : Nat) :
    (List.range n).map (backIndex n) = (List.range n).reverse := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have start : List.range (n+1) = 0 :: (List.range n).map (fun i => 1+i) := by
      rw [Nat.add_comm,List.range_add];rfl
    rw [start,List.map_cons,List.map_map,show (backIndex (n+1)) ∘ (fun i => 1+i) =
      backIndex n by funext i;simp [backIndex];omega,ih]
    rw [← start,List.range_succ,List.reverse_append]
    simp [backIndex]

def leftCol (c e : Nat) (g : Nat → Nat) : Column :=
  ⟨c+1-e,fun j => g (backIndex (c+1-e) j)⟩

def rightCol (h c : Nat) (g : Nat → Nat) : Column :=
  ⟨h-(c+1),fun j => g (c+1+j)⟩

def copies (x y a : Nat) := (if x=a then 1 else 0) + (if y=a then 1 else 0)
def rawPair (h c e : Nat) (g : Nat → Nat) (a : Nat) : Job :=
  ⟨raw (leftCol c e g) a,raw (rightCol h c g) a⟩

structure TimeSplit (h c e : Nat) (g : Nat → Nat) : Prop where
  bit : e≤1
  cut : c≤h
  size : c+1-e≤h
  center : e=1 → c<h → g c=0

variable {h c e a : Nat} {g : Nat → Nat}

theorem widthCount (C : Column) (a : Nat) : width C a =
    (List.range C.n).countP (fun i => decide (C.g i=a)) := by
  simp only [width,members,assigned,List.countP_eq_length_filter]

theorem rawStop (C : Column) (a : Nat) : (raw C a).stop = last C a := by
  have := noLater C a
  unfold raw Seg.stop
  simp;omega

theorem atRank {C : Column} {j : Nat} (r : j<C.n) (d : C.g j=a) :
    0<width C a ∧ j<last C a := by
  subst a
  have e : j ∈ members C (C.g j) := (mem _ _ _ _).mpr ⟨r,rfl⟩
  exact ⟨List.length_pos_of_mem e,owned C _ r⟩

theorem splitCount (s : TimeSplit h c e g) (pos : 0<a) :
    (assigned (h+2) g a).length = width (leftCol c e g) a +
      width (rightCol h c g) a + copies (g h) (g (h+1)) a := by
  let P (i : Nat) := decide (g i=a)
  have left : width (leftCol c e g) a = (List.range (c+1-e)).countP P := by
    rw [widthCount]
    have z := congrArg (List.countP P) (reversed (c+1-e))
    rw [List.countP_map,List.countP_reverse] at z
    exact z
  have right : width (rightCol h c g) a =
      ((List.range (h-(c+1))).map (fun j => c+1+j)).countP P := by
    rw [widthCount,List.countP_map];rfl
  obtain ⟨bit,cut,size,center⟩ := s
  have core : (List.range h).countP P =
      width (leftCol c e g) a + width (rightCol h c g) a := by
    rw [left,right]
    by_cases eq : c=h
    · subst h
      rw [show c+1-e=c by omega,show c-(c+1)=0 by omega]
      simp
    have z : List.range h = List.range (c+1) ++
        (List.range (h-(c+1))).map (fun j => c+1+j) := by
      rw [← List.range_add,show c+1+(h-(c+1))=h by omega]
    rw [z,List.countP_append]
    by_cases marked : e=1
    · have gc := center marked (by omega)
      rw [show c+1-e=c by omega,List.range_succ,List.countP_append]
      simp [P,gc,show 0 ≠ a by omega]
    rw [show e=0 by omega,Nat.sub_zero]
  change ((List.range (h+2)).filter P).length = _
  rw [← List.countP_eq_length_filter,List.range_succ,List.range_succ,
    List.countP_append,List.countP_append,core]
  simp [copies,P,Nat.add_assoc]
#print axioms splitCount
end Cooling65.Packing
