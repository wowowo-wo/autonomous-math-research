import Arm
namespace Cooling65
open Cooling63

structure Spider where
  arms : Nat
  len : Nat → Nat
  pos : ∀ a, 0<a → a≤arms → 1≤len a

variable (S : Spider)

def Valid (a x : Nat) :=
  a ≤ S.arms ∧ ((a=0 ∧ x=0) ∨ (a>0 ∧ x>0 ∧ x ≤ S.len a))

abbrev Point := {p : Nat × Nat // Valid S p.1 p.2}
def A (v : Point S) := v.val.1
def X (v : Point S) := v.val.2
def center : Point S := ⟨(0,0),Nat.zero_le _,Or.inl ⟨rfl,rfl⟩⟩
def D (v w : Point S) :=
  if A S v = A S w then delta (X S v) (X S w) else X S v + X S w
def Near (v w : Point S) := D S v w ≤ 1

theorem valid (v : Point S) : Valid S (A S v) (X S v) := v.property
theorem zero (v w : Point S) : D S v w=0 ↔ w=v := by
  constructor
  · intro e
    have := valid S v
    have := valid S w
    unfold Valid at *
    unfold D delta at e
    apply Subtype.ext
    apply Prod.ext
    · change A S w=A S v; split at e <;> omega
    change X S w=X S v; split at e <;> omega
  rintro rfl
  simp [D,delta]

theorem sym (v w : Point S) : D S v w=D S w v := by
  unfold D delta; split <;> split <;> omega

theorem tri (x y z : Point S) : D S x z ≤ D S x y + D S y z := by
  unfold D delta; split <;> split <;> split <;> omega

theorem pred (a b : Point S) (ne : a≠b) :
    ∃ y, D S y b=1 ∧ D S a y + 1 = D S a b := by
  have va := valid S a
  have vb := valid S b
  have nz : D S a b ≠ 0 := fun e => ne ((zero S _ _).mp e).symm
  unfold Valid at va vb
  by_cases up : A S a=A S b ∧ X S a>X S b
  · let y : Point S := ⟨(A S a,X S b+1),by change Valid S (A S a) (X S b+1); unfold Valid; omega⟩
    have ay : A S y = A S a := rfl
    have xy : X S y = X S b+1 := rfl
    refine ⟨y,?_,?_⟩
    all_goals unfold D delta; rw [ay,xy]; repeat' first | omega | split
  by_cases far : X S b≥2
  · let y : Point S := ⟨(A S b,X S b-1),by change Valid S (A S b) (X S b-1); unfold Valid; omega⟩
    have ay : A S y = A S b := rfl
    have xy : X S y = X S b-1 := rfl
    refine ⟨y,?_,?_⟩
    · unfold D delta; rw [ay,xy,ite_eq_left rfl]; omega
    unfold D delta at *
    rw [ay,xy]; split at nz <;> split <;> omega
  by_cases one : X S b=1
  · refine ⟨center S,?_,?_⟩
    all_goals
      have ay : A S (center S)=0 := rfl
      have xy : X S (center S)=0 := rfl
      unfold D delta at *
      rw [ay,xy]
      split at nz <;> (repeat' first | omega | split)
  let y : Point S := ⟨(A S a,1),by
    change Valid S (A S a) 1
    unfold Valid
    unfold D delta at nz
    split at nz <;> omega⟩
  have ay : A S y=A S a := rfl
  have xy : X S y=1 := rfl
  refine ⟨y,?_,?_⟩
  all_goals
    unfold D delta at *
    rw [ay,xy]
    split at nz <;> (repeat' first | omega | split)

theorem metric : MetricOf (Near S) (D S) := by
  refine ⟨zero S,?_⟩
  intro a b k
  constructor
  · intro h
    by_cases eq : a=b
    · subst b
      have := (zero S a a).mpr rfl
      exact ⟨a,by omega,by unfold Near; omega⟩
    obtain ⟨z,e,d⟩ := pred S a b eq
    exact ⟨z,by omega,Nat.le_of_eq e⟩
  rintro ⟨z,h,q⟩
  unfold Near at q
  have := tri S a z b
  omega

def stamp (q i : Nat) := min i (q-2)
theorem mono (q i j : Nat) (_h : i<j) : stamp q i ≤ stamp q j := by unfold stamp; omega

theorem allPairs (q : Nat) (f : Nat → Point S) :
    Witness (D S) q f ↔
      ∀ i, i<q → ∀ j, j<q → i≠j → delta (stamp q i) (stamp q j) < D S (f i) (f j) := by
  constructor
  · intro w i iq j jq ne
    unfold delta stamp
    by_cases ij : i<j
    · have := w i j ij jq; omega
    have := w j i (by omega) iq
    rw [sym]; omega
  intro h i j ij jq
  have := h i (by omega) j jq (by omega)
  unfold delta stamp at this
  omega

#print axioms metric
end Cooling65

