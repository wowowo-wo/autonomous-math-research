import Normal
namespace Cooling65.Packing

-- One ordinary gap. x is its left endpoint, y the target inclusive rank.
def Advance (e x L : Nat) := max x ((x+L+1-e)/2)

theorem advanceMono (e L : Nat) {x y : Nat} (h : x≤y) :
    Advance e x L ≤ Advance e y L := by unfold Advance; omega

theorem advanceFits (e x L z : Nat) :
    (x≤z ∧ z≤Advance e x L) ↔ x=z ∨ (x<z ∧ x+2*(z-x)-1+e ≤ L) := by
  unfold Advance; omega

theorem swapAdvance (e x a b : Nat) (h : b ≤ a) :
    Advance e (Advance e x a) b ≤ Advance e (Advance e x b) a := by
  unfold Advance
  by_cases trivial : x+a+1-e < 2*(x+1)
  · omega
  by_cases stop : (x+a+1-e)/2 + b+1-e < 2*((x+a+1-e)/2+1)
  · omega
  have aux (z : Nat) : (2*z ≤ x+a+1-e → z+1+e≤b →
      2*((z+b+1-e)/2) ≤ (x+b+1-e)/2+a+1-e) := by
    intro hz hb
    omega
  have := aux ((x+a+1-e)/2) (by omega) (by omega)
  omega

def Reach (e x : Nat) : List Nat → Nat
  | [] => x
  | a::L => Reach e (Advance e x a) L

def Steps (e : Nat) : Nat → List Nat → Nat → Prop
  | x, [], y => y=x
  | x, a::L, y => ∃ z, (x=z ∨ (x<z ∧ x+2*(z-x)-1+e≤a)) ∧ Steps e z L y

theorem monotoneReach (e : Nat) (L : List Nat) {x y : Nat} (h : x≤y) :
    Reach e x L ≤ Reach e y L := by
  induction L generalizing x y with
  | nil => exact h
  | cons a L ih => exact ih (advanceMono e a h)

theorem greedy (e x y : Nat) (L : List Nat) :
    Steps e x L y ↔ x ≤ y ∧ y ≤ Reach e x L := by
  induction L generalizing x with
  | nil => rw [Steps,Reach]; omega
  | cons a L ih =>
    rw [Steps,Reach]
    constructor
    · rintro ⟨z,ok,s⟩
      obtain ⟨xz,b⟩ := (advanceFits _ _ _ _).mpr ok
      obtain ⟨zy,v⟩ := (ih z).mp s
      exact ⟨Nat.le_trans xz zy,Nat.le_trans v (monotoneReach _ _ b)⟩
    rintro ⟨xy,bd⟩
    by_cases h : y≤Advance e x a
    · refine ⟨y,(advanceFits _ _ _ _).mp ⟨xy,h⟩,(ih _).mpr ⟨by omega,?_⟩⟩
      clear ih h bd
      induction L generalizing y x with
      | nil => exact Nat.le_refl _
      | cons b L ih =>
        have up : y≤Advance e y b := by unfold Advance; omega
        exact Nat.le_trans up (ih (Advance e y b) y up)
    have up : x≤Advance e x a := by unfold Advance; omega
    exact ⟨_,(advanceFits e x a _).mp ⟨up,Nat.le_refl _⟩,(ih _).mpr ⟨by omega,bd⟩⟩

def push (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b::L => if a≤b then a::b::L else b::push a L

def sorted : List Nat → List Nat
  | [] => []
  | a::L => push a (sorted L)

theorem pushPerm (a : Nat) (L : List Nat) : (push a L).Perm (a::L) := by
  induction L with
  | nil => exact .refl _
  | cons b L ih =>
    rw [push]; split
    · exact .refl _
    exact (List.Perm.cons b ih).trans (.swap a b L)

theorem sortedPerm (L : List Nat) : (sorted L).Perm L := by
  induction L with
  | nil => exact .refl _
  | cons a L ih => exact (pushPerm a _).trans (.cons a ih)

theorem pushOrder (a : Nat) (L : List Nat) (order : L.Pairwise (· ≤ ·)) :
    (push a L).Pairwise (· ≤ ·) := by
  induction L with
  | nil => simp [push]
  | cons b L ih =>
    obtain ⟨all,rest⟩ := List.pairwise_cons.mp order
    rw [push]; split
    · next h =>
      refine List.pairwise_cons.mpr ⟨?_,List.pairwise_cons.mpr ⟨all,rest⟩⟩
      intro c hc
      rcases List.mem_cons.mp hc with eq|mem
      · omega
      exact Nat.le_trans h (all _ mem)
    · next h =>
      refine List.pairwise_cons.mpr ⟨?_,ih rest⟩
      intro c hc
      rcases List.mem_cons.mp ((pushPerm a L).mem_iff.mp hc) with eq|mem
      · omega
      exact all _ mem

theorem sortedOrder (L : List Nat) : (sorted L).Pairwise (· ≤ ·) := by
  induction L with
  | nil => simp [sorted]
  | cons a L ih => exact pushOrder a _ ih

theorem pushReach (e x a : Nat) (L : List Nat) :
    Reach e x (a::L) ≤ Reach e x (push a L) := by
  induction L generalizing x with
  | nil => exact Nat.le_refl _
  | cons b L ih =>
    rw [push]; split
    · exact Nat.le_refl _
    · next h =>
      exact Nat.le_trans (monotoneReach e L (swapAdvance e x a b (by omega))) (ih _)

theorem sortedReach (e x : Nat) (L : List Nat) :
    Reach e x L ≤ Reach e x (sorted L) := by
  induction L generalizing x with
  | nil => exact Nat.le_refl _
  | cons a L ih => exact Nat.le_trans (ih (Advance e x a)) (pushReach e x a _)

theorem sortGap (e x y : Nat) (L : List Nat) (s : Steps e x L y) :
    Steps e x (sorted L) y := by
  obtain ⟨xy,b⟩ := (greedy e x y L).mp s
  exact (greedy e x y _).mpr ⟨xy,Nat.le_trans b (sortedReach _ _ _)⟩

#print axioms sortGap
end Cooling65.Packing

