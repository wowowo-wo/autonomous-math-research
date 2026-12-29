import Multicoloring.MagicSquare

/-! Six four-outcome cliques, without extra binary vertices.
Conflicts across cliques identify the shared observables. -/

namespace Multicoloring.Magic

abbrev Outcome := Bool × Bool

def fst : Outcome → Bool := Prod.fst
def snd : Outcome → Bool := Prod.snd
def parity (i : Outcome) := i.1 ^^ i.2
def oddParity (i : Outcome) := !(parity i)

variable {R : Type} [Ring R]

def signed (b : Bool) (x : R) : R := if b then -x else x

def sign (p : Outcome → R) (b : Outcome → Bool) : R := ∑ i, signed (b i) (p i)

structure Partition (p : Outcome → R) : Prop where
  sum : ∑ i, p i = 1
  mul : ∀ i j, p i * p j = if i = j then p i else 0

def Consistent (p q : Outcome → R) (b c : Outcome → Bool) : Prop :=
  ∀ i j, b i ≠ c j → p i * q j = 0

variable {p q : Outcome → R}

theorem Consistent.eq (hp : Partition p) (hq : Partition q)
    {b c : Outcome → Bool} (hc : Consistent p q b c) :
    sign p b = sign q c := by
  calc
    _ = sign p b * ∑ j, q j := by rw [hq.sum, mul_one]
    _ = (∑ i, p i) * sign q c := by
      unfold sign
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : b i = c j
      · rw [h]
        cases c j <;> simp [signed]
      · specialize hc i j h
        cases b i <;> cases c j <;> simp [signed, hc]
    _ = _ := by rw [hp.sum, one_mul]

theorem Partition.sign_mul (h : Partition p)
    (b c : Outcome → Bool) : sign p b * sign p c = sign p (fun i => b i ^^ c i) := by
  unfold sign
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · cases hb : b i <;> cases hc : c i <;> simp [signed, h.mul, hb, hc]
  · intro j _ hj
    cases b i <;> cases c j <;> simp [signed, h.mul, Ne.symm hj]
  · simp

theorem Partition.line (h : Partition p) : Line (sign p fst) (sign p snd) (sign p parity) := by
  constructor
  · rw [h.sign_mul]
    simpa [sign, signed] using h.sum
  · rw [h.sign_mul]
    simpa [sign, signed] using h.sum
  · exact h.sign_mul _ _
  · rw [h.sign_mul]
    congr 1
    funext i
    exact Bool.xor_comm _ _

theorem sign_odd (p : Outcome → R) : sign p oddParity = -sign p parity := by
  unfold sign
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold oddParity
  cases parity i <;> simp [signed]


structure ArrayFit (u v w x y z : Outcome → R) : Prop where
  pu : Partition u
  pv : Partition v
  pw : Partition w
  px : Partition x
  py : Partition y
  pz : Partition z
  ux : Consistent u x fst fst
  uy : Consistent u y snd fst
  uz : Consistent u z parity fst
  vx : Consistent v x fst snd
  vy : Consistent v y snd snd
  vz : Consistent v z parity snd
  wx : Consistent w x fst parity
  wy : Consistent w y snd parity
  wz : Consistent w z parity oddParity

variable {u v w x y z : Outcome → R}

theorem ArrayFit.square (s : ArrayFit u v w x y z) :
    Square (sign u fst) (sign u snd) (sign v fst) (sign v snd)
      (sign u parity) (sign v parity) (sign w fst) (sign w snd) (sign w parity) := by
  refine ⟨s.pu.line, s.pv.line, s.pw.line, ?_, ?_, ?_⟩
  · rw [s.ux.eq s.pu s.px, s.vx.eq s.pv s.px, s.wx.eq s.pw s.px]
    exact s.px.line
  · rw [s.uy.eq s.pu s.py, s.vy.eq s.pv s.py, s.wy.eq s.pw s.py]
    exact s.py.line
  · rw [s.uz.eq s.pu s.pz, s.vz.eq s.pv s.pz, s.wz.eq s.pw s.pz, sign_odd, neg_neg]
    exact s.pz.line

end Multicoloring.Magic
