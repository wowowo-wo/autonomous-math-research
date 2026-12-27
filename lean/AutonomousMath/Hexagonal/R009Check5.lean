import R009Half5
namespace Hex.Five
open Tree

def allBits : Nat := 2^60 - 1
def upBits : Nat := allBits / 31 * 15
def downBits : Nat := allBits / 31 * 30
def grow (m : Nat) :=
  m ||| (m <<< 5) ||| (m >>> 5) ||| ((m &&& upBits) <<< 1) |||
  ((m &&& downBits) >>> 1) ||| ((m &&& upBits) >>> 4) ||| ((m &&& downBits) <<< 4)

def flood (empty : Nat) : Nat → Nat → Nat
| 0,s => s
| k+1,s =>
  let next := grow s &&& empty
  if next = s then s else flood empty k next

def admissible (z m l : Nat) :=
  let p := hit l
  let n := (HP 5 12).countP p
  decide (13 ≤ n ∧ n+m ≤ 47) &&
  (HP 5 12).all fun x =>
    if hit z x then !p x
    else (if p x then decide (x.1 ≤ 6) else decide (5 ≤ x.1)) &&
      (nbr x).all fun y => hit z y || (p x == p y)

def search (z m : Nat) : Nat → Nat → Bool
| 0,l => admissible z m l
| k+1,l =>
  admissible z m l ||
  let rem := allBits ^^^ (z ||| l)
  let seed := rem &&& (2^60 - rem)
  search z m k (l ||| flood rem 30 seed)

def test (m z : Nat) := search z m 2 (flood (allBits ^^^ z) 30 1)

theorem inHP {x : V} (f : Fits 12 5 x) : x ∈ HP 5 12 := by
  unfold Fits at f
  exact List.mem_flatMap.mpr ⟨x.1.toNat,List.mem_range.mpr (by omega),
    List.mem_map.mpr ⟨x.2.toNat,List.mem_range.mpr (by omega),
      Prod.ext (by simp;omega) (by simp;omega)⟩⟩

theorem valid {z m l : Nat} (a : admissible z m l) : Window (hit z) (hit l) m := by
  unfold admissible at a
  obtain ⟨e,h⟩ := Bool.and_eq_true_iff.mp a
  have d := of_decide_eq_true e
  have s := List.all_eq_true.mp h
  refine ⟨?_,?_,?_,d⟩
  · intro x f u
    have q := s x (inHP f)
    simp [u] at q
    exact q
  · intro x f u
    have q := s x (inHP f)
    cases k : hit l x <;> simp [u,k] at q ⊢ <;> exact q.1
  intro x y f g u v ad
  have q := s x (inHP f)
  rw [ite_eq_right (by simp [u])] at q
  have r := List.all_eq_true.mp (Bool.and_eq_true_iff.mp q).2 y (neighbor ad g)
  simpa [v] using r

theorem found {z m k l : Nat} (a : search z m k l) : ∃ p, Window (hit z) p m := by
  induction k generalizing l with
  | zero => exact ⟨_,valid a⟩
  | succ k ih =>
    rw [search,Bool.or_eq_true_iff] at a
    exact a.elim (fun h => ⟨_,valid h⟩) ih

def tiles (i j : Nat) := dedup (join (halves (5,2) i) (halves (6,2) j))
def allPass (i j : Nat) := (tiles i j).all (test (i+j))
#print axioms found
end Hex.Five
