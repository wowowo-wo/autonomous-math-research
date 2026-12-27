import Restore
namespace Cooling65.Packing
open Cooling63

abbrev Key65 := Nat × Nat × Nat × Nat

def decodeBook (S : Spider) (h : Nat) (k : Key65) : Option (Book S h) :=
  let (c,e,x,y) := k
  if p : e≤1 ∧ c≤h ∧ c+1-e≤h ∧ x≤S.arms ∧ y≤S.arms ∧
      (x=0 ∨ y=0 → c=h ∧ e=1) ∧ (x≠0 ∨ y≠0) then
    some ⟨c,e,x,y,p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2.1,p.2.2.2.2.2.2⟩
  else none

def pairs65 {α β : Type} (l : List α) (r : List β) :=
  l.flatMap fun a => r.map (Prod.mk a)

theorem memPairs65 {α β : Type} {l : List α} {r : List β} {a : α} {b : β} :
    (a,b) ∈ pairs65 l r ↔ a∈l ∧ b∈r := by
  simp [pairs65]

@[simp] theorem lengthPairs65 {α β : Type} (l : List α) (r : List β) :
    (pairs65 l r).length = l.length*r.length := by
  induction l with
  | nil => simp [pairs65]
  | cons a l ih =>
    unfold pairs65 at *
    simp [ih,Nat.add_mul,Nat.add_comm]

def keys65 (S : Spider) (h : Nat) : List Key65 :=
  let arms := List.range (S.arms+1)
  pairs65 (List.range (h+1)) (pairs65 (List.range 2) (pairs65 arms arms))

def books (S : Spider) (h : Nat) := (keys65 S h).filterMap (decodeBook S h)

variable {S : Spider} {h : Nat}

theorem allBooks (b : Book S h) : b ∈ books S h := by
  refine List.mem_filterMap.mpr ⟨(b.c,b.e,b.x,b.y),?_,?_⟩
  · simp only [keys65,memPairs65,List.mem_range]
    have := b.cut
    have := b.bit
    have := b.bx
    have := b.by'
    omega
  · simp only [decodeBook]
    rw [dite_eq_left ⟨b.bit,b.cut,b.span,b.bx,b.by',b.special,b.distinct⟩]

theorem bookCount (S : Spider) (h : Nat) :
    (books S h).length ≤ (h+1)*(2*((S.arms+1)*(S.arms+1))) := by
  unfold books
  apply Nat.le_trans (List.length_filterMap_le _ _)
  simp [keys65]

theorem decideBooks (big : 1≤h) (test : Book S h → Bool)
    (ok : ∀ b, test b=true ↔ ∃ J, Best b.problem J) :
    (books S h).any test = true ↔ run S (h+2)=true := by
  rw [List.any_eq_true,optimal_iff big]
  constructor
  · rintro ⟨b,_,p⟩; exact ⟨b,(ok b).mp p⟩
  rintro ⟨b,p⟩;exact ⟨b,allBooks b,(ok b).mpr p⟩

#print axioms allBooks
#print axioms bookCount
#print axioms decideBooks
end Cooling65.Packing
