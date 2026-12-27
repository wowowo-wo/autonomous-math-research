import Std

namespace Cooling65.Packing
structure Seg where
  x : Nat
  w : Nat

def Seg.stop (u : Seg) := u.x+u.w
def Apart (u v : Seg) := u.w=0 ∨ v.w=0 ∨ u.stop≤v.x ∨ v.stop≤u.x

theorem Apart.symm {u v : Seg} (h : Apart u v) : Apart v u := by
  unfold Apart at *; omega

def Earlier (u v : Seg) := v.w=u.w ∧ v.x ≤ u.x

-- Move the two distinguished intervals together with an entire intervening
-- block. The start of a zero-length interval is immaterial.
structure Move (a b a' b' : Seg) (f : Seg → Seg) : Prop where
  total : a'.w+b'.w = a.w+b.w
  limit : a'.stop ≤ max a.stop b.stop ∧ b'.stop ≤ max a.stop b.stop
  dis : Apart a' b'
  shr : ∀ v, Earlier v (f v)
  safe : ∀ v, Apart a v → Apart b v → Apart a' (f v) ∧ Apart b' (f v)
  both : ∀ v w, Apart a v → Apart b v → Apart a w → Apart b w →
    Apart v w → Apart (f v) (f w)

variable {a b a' b' : Seg} {f : Seg → Seg}
theorem Move.rev (h : Move a b a' b' f) : Move b a b' a' f where
  total := by rw [Nat.add_comm,h.total,Nat.add_comm]
  limit := by rw [Nat.max_comm]; exact h.limit.symm
  dis := h.dis.symm
  shr := h.shr
  safe := fun v x y => (h.safe v y x).symm
  both := fun v w x y z t => h.both v w y x t z

theorem Move.swap (h : Move a b a' b' f) : Move a b b' a' f where
  total := by rw [Nat.add_comm,h.total]
  limit := h.limit.symm
  dis := h.dis.symm
  shr := h.shr
  safe := fun v x y => (h.safe v x y).symm
  both := h.both

def slide (a b : Seg) (r : Nat) (v : Seg) : Seg :=
  if a.stop ≤ v.x ∧ v.stop ≤ b.x then ⟨v.x-r,v.w⟩ else v

theorem shift (a b : Seg) (r : Nat) (bd : r≤a.w) (before : a.w=0 ∨ a.stop ≤ b.x)
    (pos : b.w>0) :
    Move a b ⟨a.x,a.w-r⟩ ⟨b.x-r,b.w+r⟩ (slide a b r) := by
  constructor
  · dsimp only; omega
  · unfold Seg.stop at *; dsimp only; omega
  · unfold Apart Seg.stop at *; dsimp only; omega
  · intro v
    unfold Earlier slide; split <;> (try dsimp only) <;> omega
  · intro v av bv
    unfold Apart slide at *
    unfold Seg.stop at *
    split <;> (try dsimp only) <;> omega
  intro v w av bv aw bw vw
  unfold Apart slide at *
  unfold Seg.stop at *
  split <;> split <;> (try dsimp only) <;> omega

structure Job where
  l : Seg
  r : Seg

def score (j : Job) :=
  if j.l.w=0 ∨ j.r.w=0 then 0 else j.l.stop+j.r.stop

def price (e : Nat) (j : Job) :=
  if j.l.w=0 then if j.r.w=0 then 0 else j.r.x+2*j.r.w-1+e
  else if j.r.w=0 then j.l.x+2*j.l.w-1+e
  else j.l.x+j.r.x+2*(j.l.w+j.r.w)+min j.l.stop j.r.stop - 2+2*e

def Split (j : Job) := 0<j.l.w ∧ 0<j.r.w
def Shift (a b : Job) := Earlier a.l b.l ∧ Earlier a.r b.r

theorem scoreEarlier {a b : Job} (h : Shift a b) : score b ≤ score a := by
  unfold score Shift Earlier at *
  unfold Seg.stop at *
  split <;> split <;> omega

theorem priceEarlier (e : Nat) {a b : Job} (h : Shift a b) : price e b ≤ price e a := by
  unfold Shift Earlier price at *
  unfold Seg.stop at *
  rw [h.1.1,h.2.1]
  split <;> split <;> omega

structure Exchange (A B P Q : Job) (f g : Seg → Seg) : Prop where
  left : Move A.l B.l P.l Q.l f
  right : Move A.r B.r P.r Q.r g
  gain : score P + score Q < score A + score B

theorem crossed (e : Nat) (A B : Job) (sa : Split A) (sb : Split B)
    (left : B.l.stop ≤ A.l.x) (right : A.r.stop ≤ B.r.x) (small : B.l.w ≤ A.r.w) :
    ∃ P Q f g, Exchange A B P Q f g ∧ price e P ≤ price e A ∧ price e Q ≤ price e B := by
  let c := B.l.w
  let P : Job := ⟨⟨A.l.x-c,A.l.w+c⟩,⟨A.r.x,A.r.w-c⟩⟩
  let Q : Job := ⟨⟨B.l.x,B.l.w-c⟩,⟨B.r.x-c,B.r.w+c⟩⟩
  refine ⟨P,Q,_,_,⟨(shift B.l A.l c (Nat.le_refl _) (Or.inr left) sa.1).rev,
    shift A.r B.r c small (Or.inr right) sb.2,?_⟩,?_,?_⟩
  all_goals
    unfold Split at sa sb
    simp only [price,score,P,Q,c,Seg.stop] at *
    repeat' first | omega | split

def threshold (e : Nat) (j : Job) := 2*min j.l.stop j.r.stop-1+e

theorem separate (e : Nat) (A B : Job) (sb : Split B)
    (left : A.l.w=0 ∨ A.l.stop ≤ B.l.x) (right : A.r.w=0 ∨ A.r.stop ≤ B.r.x)
    (order : B.l.stop ≤ B.r.stop) :
    ∃ P Q f g, Exchange A B P Q f g ∧ price e P ≤ max (price e A) (threshold e B) ∧
       price e Q ≤ price e B := by
  let D := B.l.x+2*B.l.w+B.l.stop-1+e
  let r := min A.r.w D
  let P : Job := ⟨⟨B.l.x-A.l.w,B.l.w+A.l.w⟩,⟨A.r.x,A.r.w-r⟩⟩
  let Q : Job := ⟨⟨A.l.x,A.l.w-A.l.w⟩,⟨B.r.x-r,B.r.w+r⟩⟩
  have move := (shift A.l B.l A.l.w (Nat.le_refl _) left sb.1).swap
  refine ⟨P,Q,_,_,⟨move,shift A.r B.r r (Nat.min_le_left _ _) right sb.2,?_⟩,?_,?_⟩
  all_goals
    unfold Split at sb
    clear move
    have rd : r=min A.r.w (B.l.x+2*B.l.w+B.l.stop-1+e) := rfl
    simp only [price,score,threshold,P,Q,Seg.stop,Nat.sub_self,true_or,ite_true] at *
    repeat' first | split | omega

#print axioms crossed
#print axioms separate
end Cooling65.Packing

