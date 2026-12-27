import R009Sort5
namespace Hex.Five
open Tree

def tr (i : Int) (x : V) : V := (i+x.1,x.2)
def totalIn (p : V → Bool) (i : Int) (w : Nat) :=
  (HP 5 w).countP (fun x => p (tr i x))

theorem tr_add (p : V → Bool) (i : Int) (a b : Nat) :
    totalIn p i (a+b) = totalIn p i a + totalIn p (i+a) b := by
  unfold totalIn
  rw [hp_add,List.countP_append,List.countP_map]
  congr 1
  apply List.countP_congr
  intro x _
  simp [tr,shift,Int.add_assoc]

theorem uniform (p : V → Bool) (i : Int) (w : Nat) (b : Bool)
    (h : ∀ x : V, i ≤ x.1 → x.1 < i+w → 0 ≤ x.2 → x.2 < 5 → p x=b) :
    totalIn p i w % 5 = 0 := by
  have const (x : V) (hx : x ∈ HP 5 w) : p (tr i x)=b := by
    have z := hp_mem hx
    unfold Fits at z
    apply h <;> simp [tr] <;> omega
  cases b with
  | true =>
    unfold totalIn
    rw [List.countP_eq_length.mpr const,hp_size];omega
  | false =>
    unfold totalIn
    rw [List.countP_eq_zero.mpr (fun x hx => by simp [const x hx])]

theorem resize (p : V → Bool) (i j : Int) (w n : Nat)
    (a : ∀ x : V, min i j ≤ x.1 → x.1 < max i j → 0 ≤ x.2 → x.2 < 5 → p x=true)
    (b : ∀ x : V, min (i+w) (j+n) ≤ x.1 → x.1 < max (i+w) (j+n) →
       0 ≤ x.2 → x.2 < 5 → p x=false) :
    totalIn p i w % 5 = totalIn p j n % 5 := by
  let start := min i j
  let finish := max (i+w) (j+n)
  have pad (k : Int) (m : Nat) (h : start ≤ k ∧ k ≤ max i j)
      (g : min (i+w) (j+n) ≤ k+m ∧ k+m ≤ finish) :
      totalIn p start (finish-start).toNat % 5 = totalIn p k m % 5 := by
    let l := (k-start).toNat
    let r := (finish-(k+m)).toNat
    have u := uniform p start l true (by
      intro x hx he
      apply a x hx
      unfold l at he;omega)
    have v := uniform p (k+m) r false (by
      intro x hx he
      apply b x (by omega)
      change x.1 < finish
      unfold r at he;omega)
    have eq : start+l=k := by unfold l;omega
    have len : (finish-start).toNat = l+(m+r) := by unfold l r;omega
    rw [len,tr_add,eq,tr_add]
    omega
  exact (pad i w (by unfold start;omega) (by unfold finish;omega)).symm.trans
    (pad j n (by unfold start;omega) (by unfold finish;omega))

def Window (rocks p : V → Bool) (m : Nat) : Prop :=
  (∀ x, Fits 12 5 x → rocks x → p x=false) ∧
  (∀ x, Fits 12 5 x → rocks x=false →
    (p x=true → x.1 ≤ 6) ∧ (p x=false → 5 ≤ x.1)) ∧
  (∀ x y, Fits 12 5 x → Fits 12 5 y → rocks x=false → rocks y=false →
      Adj x y → p x=p y) ∧
  13 ≤ (HP 5 12).countP p ∧ (HP 5 12).countP p+m ≤ 47

def extend (p : V → Bool) (x : V) :=
  if x.1 < 0 then true else if x.1 < 12 then p x else false

theorem outside {rocks p : V → Bool} {m : Nat} (h : Window rocks p m)
    {x : V} (row : 0 ≤ x.2 ∧ x.2 < 5) (free : rocks x=false) :
    (extend p x=true → x.1 ≤ 6) ∧ (extend p x=false → 5 ≤ x.1) := by
  unfold extend
  split
  · simp;omega
  split
  · exact h.2.1 x (by unfold Fits;omega) free
  simp;omega

theorem protect {rocks p : V → Bool} {m : Nat} (h : Window rocks p m)
    {x y : V} (rx : 0 ≤ x.2 ∧ x.2 < 5) (ry : 0 ≤ y.2 ∧ y.2 < 5)
    (u : rocks x=false) (v : rocks y=false) (ad : Adj x y) :
    extend p x = extend p y := by
  have a := outside h rx u
  have b := outside h ry v
  have c := (beside ad (show near y y 0 by simp [near])).1
  by_cases e : 0 ≤ x.1 ∧ x.1 < 12 ∧ 0 ≤ y.1 ∧ y.1 < 12
  · have eq := h.2.2.1 x y (by unfold Fits;omega) (by unfold Fits;omega) u v ad
    simp [extend,show ¬x.1<0 by omega,show ¬y.1<0 by omega,e.2.1,e.2.2.2,eq]
  cases hx : extend p x <;> cases hy : extend p y <;> simp [hx,hy] at a b ⊢ <;> omega
#print axioms resize
#print axioms protect
end Hex.Five
