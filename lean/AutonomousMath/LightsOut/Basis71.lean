import Patterns
namespace Boyles.Lift

-- Scalars in F₂ act by Boolean conjunction and addition is pointwise XOR.
def combine (P Q : Board) (c : Bool × Bool) : Board :=
  fun i k => (c.1 && P i k) ^^ (c.2 && Q i k)

def basisTwo (n : Nat) (P Q : Board) :=
  (∀ c, QuietSquare ((n:Int)+1) (combine P Q c)) ∧
  (∀ f, QuietSquare ((n:Int)+1) f → ∃ c, combine P Q c=f) ∧
  ∀ c d, combine P Q c=combine P Q d → c=d

def nullityTwo (n : Nat) := ∃ P Q, basisTwo n P Q
def side (j : Nat) := 2*3^(j+1)-1

theorem sideEdge (j : Nat) : ((side j:Int)+1)=edge j := by
  have h := size j
  unfold edge at *
  unfold side
  omega

theorem coefficients (j : Nat) (a b : Bool) :
    (solution j a b 1 1 ^^ solution j a b 1 2,solution j a b 1 2)=(a,b) := by
  have h := size j
  rw [cropEq j a b 1 1 (by decide) (by omega) (by decide) (by omega),
    cropEq j a b 1 2 (by decide) (by omega) (by decide) (by omega)]
  cases a <;> cases b <;> rfl

theorem expansion (j : Nat) (c : Bool × Bool) :
    combine (solution j true false) (solution j false true) c = solution j c.1 c.2 := by
  funext i k
  unfold combine solution crop
  split
  · simp [pattern,add,stripe,Bool.and_assoc]
  simp

theorem classify (j : Nat) (f : Board) (h : QuietSquare (edge j) f) :
    solution j (f 1 1 ^^ f 1 2) (f 1 2)=f := by
  have eq := coefficients j (f 1 1 ^^ f 1 2) (f 1 2)
  obtain ⟨u,v⟩ := Prod.mk.inj eq
  apply unique j (works _ _ _) h _ v
  rw [v] at u
  exact Bool.xor_left_inj.mp u

theorem explicitBasis (j : Nat) :
    basisTwo (side j) (solution j true false) (solution j false true) := by
  unfold basisTwo
  rw [sideEdge]
  constructor
  · intro c;rw [expansion];exact works _ _ _
  constructor
  · intro f h
    exact ⟨(f 1 1 ^^ f 1 2,f 1 2),by rw [expansion];exact classify j f h⟩
  intro c d h
  rw [expansion,expansion] at h
  have e := coefficients j c.1 c.2
  rw [h,coefficients] at e
  exact e.symm

theorem conjecture51 (k : Nat) (positive : 0<k) : nullityTwo (2*3^k-1) := by
  cases k with
  | zero => omega
  | succ j => exact ⟨_,_,explicitBasis j⟩

theorem infinitelyMany (bound : Nat) : ∃ n, bound<n ∧ nullityTwo n := by
  have grow (k : Nat) : k+1≤3^k := by
    induction k with
    | zero => decide
    | succ k ih => rw [Nat.pow_succ];omega
  exact ⟨_,by have := grow (bound+1);show bound<2*3^(bound+1)-1;omega,
    conjecture51 (bound+1) (by omega)⟩

#print axioms explicitBasis
#print axioms conjecture51
#print axioms infinitelyMany
end Boyles.Lift
