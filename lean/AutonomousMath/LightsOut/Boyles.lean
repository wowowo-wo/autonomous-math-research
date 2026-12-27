import Init
namespace Boyles
set_option maxHeartbeats 2000000
variable {n : Nat}

-- Rows 1 through n, with zero rows on either side. The shifts are
-- zero-padded, and the two vertical neighbours enter by XOR.
def nextRow (a b : BitVec n) := a ^^^ b ^^^ (b <<< 1) ^^^ (b >>> 1)

def Quiet (B : Nat → BitVec n) : Prop :=
  B 0 = 0 ∧ B (n+1) = 0 ∧
  ∀ i, i < n → (nextRow (B i) (B (i+1)) ^^^ B (i+2)) = 0

def Unique (n : Nat) := ∀ B : Nat → BitVec n, Quiet B → ∀ i, i ≤ n → B i = 0

def rows (x : BitVec n) : Nat → BitVec n × BitVec n
  | 0 => (0,x)
  | k+1 => let p := rows x k; (p.2,nextRow p.1 p.2)

def last (x : BitVec n) := (rows x n).2

theorem plus (a b c d : BitVec n) :
    nextRow (a ^^^ b) (c ^^^ d) = nextRow a c ^^^ nextRow b d := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [nextRow, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> cases d.getLsbD i <;>
    simp [hi] <;> grind

theorem linear (x y : BitVec n) : last (x ^^^ y) = last x ^^^ last y := by
  have go (i) : rows (x ^^^ y) i =
      ((rows x i).1 ^^^ (rows y i).1,(rows x i).2 ^^^ (rows y i).2) := by
    induction i with
    | zero => simp [rows]
    | succ k ih => simp only [rows,ih,plus]
  simp only [last,go]

theorem trivial_iff (hn : 1 ≤ n) :
    Unique n ↔ ∀ x : BitVec n, last x = 0 → x = 0 := by
  have gen (x : BitVec n) (h : last x = 0) :
      Quiet (fun i => (rows x i).1) := by
    refine ⟨rfl,h,?_⟩
    intro i hi
    simp [rows]
  constructor
  · intro u x hx
    exact u _ (gen x hx) 1 hn
  intro h B quiet i hi
  have agree (k) (hk : k ≤ n) : rows (B 1) k = (B k,B (k+1)) := by
    induction k with
    | zero => simp [rows,quiet.1]
    | succ k ih =>
      have e := quiet.2.2 k hk
      have z := congrArg (fun a => a ^^^ B (k+2)) e
      simp only [BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero] at z
      simp [rows,ih (by omega),z]
  have zero := h (B 1) (by simp [last,agree n (Nat.le_refl _),quiet.2.1])
  have allZero (k) : rows (0 : BitVec n) k = (0,0) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [rows]; simp only [ih]; simp [nextRow]
  have e := agree i hi
  rw [zero,allZero] at e
  exact (congrArg Prod.fst e).symm

def poly (x : BitVec n) : List Bool → BitVec n
  | [] => 0
  | a :: l => (if a then x else 0) ^^^ last (poly x l)

theorem linPoly (x y : BitVec n) (l : List Bool) :
    poly (x ^^^ y) l = poly x l ^^^ poly y l := by
  induction l with
  | nil => simp [poly]
  | cons a l ih =>
    simp only [poly,ih,linear]
    cases a <;> simp
    ac_rfl

theorem basis (F : BitVec n → BitVec n)
    (lin : ∀ x y, F (x ^^^ y) = F x ^^^ F y)
    (e : ∀ i, i < n → F (1#n <<< i) = (1#n <<< i)) (x : BitVec n) : F x = x := by
  have z := lin 0 0
  simp at z
  suffices ∀ k (y : BitVec n), k ≤ n → (∀ i, k ≤ i → i < n → y.getLsbD i = false) → F y = y from
    this n x (by omega) (by intro i a b; omega)
  intro k
  induction k with
  | zero =>
    intro y _ h
    have yz : y = 0 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp [h i (by omega) hi]
    rw [yz]; exact z
  | succ k ih =>
    intro y kn h
    by_cases a : y.getLsbD k = false
    · apply ih y (by omega)
      intro i ik hi
      by_cases b : i=k
      · rwa [b]
      exact h i (by omega) hi
    have t := ih (y ^^^ (1#n <<< k)) (by omega) (by
      intro i ik hi
      simp only [BitVec.getLsbD_xor,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_one]
      by_cases b : i=k
      · subst i; have hy : y.getLsbD k = true := by grind
        rw [hy]; simp [hi,show 0<n by omega]
      simp [h i (by omega) hi,show i-k ≠ 0 by omega])
    rw [lin,e k (by omega)] at t
    have q := congrArg (fun a => a ^^^ ((1 : BitVec n) <<< k)) t
    simpa [BitVec.xor_assoc] using q

def coefficients : List Bool := [false,false,true,false,false,false,true,true,true,true,false,true,false,false,true,true,false,true,true,false,true,false,false,false,false,false,true,true]
def inverse (x : BitVec 56) := poly x coefficients

theorem unique56 : Unique 56 := by
  have test : (List.range 56).all (fun i =>
      inverse (last (1#56 <<< i)) == ((1 : BitVec 56) <<< i)) = true := by native_decide
  simp only [List.all_eq_true,List.mem_range,beq_iff_eq] at test
  have all := basis (fun x : BitVec 56 => inverse (last x))
    (fun x y => by simp only [linear,inverse,linPoly]) test
  have zero : inverse 0 = 0 := by
    have z := linPoly (0 : BitVec 56) 0 coefficients
    simpa [inverse] using z
  apply (trivial_iff (by decide)).mpr
  intro x h
  have q := all x
  change inverse (last x) = x at q
  rw [h,zero] at q
  exact q.symm

def seed : BitVec 3248 := 0x151501511405151045155511104451455154551451104445554510454501445405454000000000000000005454054450145441145554444111451545515451444111155514411514051150151500000000000000000151501511405151045155511104451455154551451104445554510454501445405454000000000000000005454054450145441145554444111451545515451444111155514411514051150151500000000000000000151501511405151045155511104451455154551451104445554510454501445405454000000000000000005454054450145441145554444111451545515451444111155514411514051150151500000000000000000151501511405151045155511104451455154551451104445554510454501445405454000000000000000005454054450145441145554444111451545515451444111155514411514051150151500000000000000000151501511405151045155511104451455154551451104445554510454501445405454000000000000000005454054450145441145554444111451545

theorem nonunique3248 : ¬ Unique 3248 := by
  have test : seed ≠ 0 ∧ last seed = 0 := by native_decide
  intro h
  exact test.1 ((trivial_iff (by decide)).mp h seed test.2)

/-- Dimension equality would in particular preserve triviality of the kernel. -/
theorem counterexample :
    ¬ (∀ a k : Nat, a%2 = 1 → ¬ 21 ∣ a → 0 < k →
      (Unique (a-1) ↔ Unique (a^k-1))) := by
  intro h
  exact nonunique3248 ((h 57 2 (by decide) (by decide) (by decide)).mp unique56)

#print axioms counterexample
end Boyles
