import R011Small
namespace Resta
set_option maxHeartbeats 2400000
structure Line where
  v : Vec
  p : Vec

def Off (m : ℤ) (u : Line) :=
  det u.v (2*u.p.1+u.v.1-m,2*u.p.2+u.v.2-m)

def fits (m a b : ℤ) := 0 ≤ a ∧ a ≤ m ∧ 0 ≤ a+b ∧ a+b ≤ m
structure OnGrid (m : ℤ) (u : Line) : Prop where
  hx : fits m u.p.1 u.v.1
  hy : fits m u.p.2 u.v.2
  right : 0 ≤ u.v.1
  unit : Int.gcd u.v.1 u.v.2 = 1

theorem inside {m : ℤ} {u : Line} (h : OnGrid m u) : Inside m u.v := by
  have a := h.hx
  have b := h.hy
  unfold fits at *
  unfold Inside X Y mag
  grind

theorem offBound {m : ℤ} {u : Line} (h : OnGrid m u) :
    mag (Off m u) ≤ height m u.v := by
  have aux (a b : ℤ) (hf : fits m a b) : mag (2*a+b-m) ≤ m-mag b := by
    unfold fits at hf; unfold mag; grind
  have l := mul_le_mul_of_nonneg_left (aux _ _ h.hy) (pos u.v.1)
  have r := mul_le_mul_of_nonneg_left (aux _ _ h.hx) (pos u.v.2)
  have subm (a b : ℤ) : mag (a-b) ≤ mag a+mag b := by unfold mag; grind
  change mag (u.v.1*(2*u.p.2+u.v.2-m)-u.v.2*(2*u.p.1+u.v.1-m)) ≤ _
  apply le_trans (subm _ _)
  rw [mm,mm]
  unfold height H X Y
  linarith only [l,r]

def D (m : ℤ) (u v w : Line) :=
  det v.v w.v * Off m u + det w.v u.v * Off m v + det u.v v.v * Off m w

def denom (u v w : Line) :=
  8 * minor v.v w.v * minor w.v u.v * minor u.v v.v

def maxArea (m : ℤ) (u v w : Line) := D m u v w ^ 2 = denom u v w * K m ^ 2
structure Triangle (m : ℤ) (u v w : Line) : Prop where
  first : OnGrid m u
  second : OnGrid m v
  third : OnGrid m w
  a : 1 ≤ minor v.v w.v
  ab : minor v.v w.v ≤ minor w.v u.v
  bc : minor w.v u.v ≤ minor u.v v.v

theorem boundD {m : ℤ} {u v w : Line} (h : Triangle m u v w) :
    mag (D m u v w) ≤ total m u.v v.v w.v := by
  unfold D total minor
  apply le_trans (ma _ _)
  apply add_le_add
  · apply le_trans (ma _ _)
    rw [mm,mm]
    exact add_le_add (mul_le_mul_of_nonneg_left (offBound h.first) (pos _))
      (mul_le_mul_of_nonneg_left (offBound h.second) (pos _))
  rw [mm]
  exact mul_le_mul_of_nonneg_left (offBound h.third) (pos _)

theorem maximum {m : ℤ} {u v w : Line} (hm : 3 ≤ m) (h : Triangle m u v w) :
    D m u v w ^ 2 ≤ denom u v w * K m ^ 2 ∧
    (maxArea m u v w → (Optimal m u.v v.v w.v ∧ minor v.v w.v=1 ∧ minor w.v u.v=1 ∧ minor u.v v.v=2) ∧ mag (D m u v w) = total m u.v v.v w.v) := by
  have r := allSizes m hm _ _ _ (inside h.first) (inside h.second) (inside h.third)
    h.first.right h.second.right h.third.right h.first.unit h.second.unit h.third.unit h.a h.ab h.bc
  have z := boundD h
  have e : mag (D m u v w)^2 = D m u v w ^ 2 := by unfold mag;split <;> ring
  have l := pow_le_pow_left₀ (pos _) z 2
  rw [e] at l
  refine ⟨le_trans l r.1,?_⟩
  intro eq
  unfold maxArea at eq
  have high : total m u.v v.v w.v ^ 2 ≤ D m u v w ^ 2 := by rw [eq];exact r.1
  refine ⟨r.2 ((le_antisymm high l).trans eq),?_⟩
  have := pos (D m u v w)
  nlinarith only [high,e,z,this]

def U (m : ℤ) : Line := ⟨(1,m-2),(0,2)⟩
def V (m : ℤ) : Line := ⟨(1,m),(0,0)⟩
def W (m : ℤ) : Line := ⟨(1,m-1),(m-1,0)⟩

theorem exampleMax (m : ℤ) (hm : 3 ≤ m) :
    Triangle m (U m) (V m) (W m) ∧ maxArea m (U m) (V m) (W m) := by
  have e (a : ℤ) : Int.gcd 1 a = 1 := by simp [Int.gcd]
  constructor
  · constructor
    · constructor <;> simp [U,fits,e] <;> omega
    · constructor <;> simp [V,fits,e] <;> omega
    · constructor <;> simp [W,fits,e] <;> omega
    all_goals simp [U,V,W,minor,mag,det]
  · have a : minor (V m).v (W m).v = 1 := by simp [V,W,minor,mag,det]
    have b : minor (W m).v (U m).v = 1 := by simp [U,W,minor,mag,det]
    have c : minor (U m).v (V m).v = 2 := by simp [U,V,minor,mag,det]
    unfold maxArea denom
    rw [a,b,c]
    simp only [D,Off,U,V,W,det,K]
    ring
#print axioms maximum
#print axioms exampleMax

-- Homogeneous coordinates for the intersection of two lines,
-- in the frame centred at the middle of the grid.
def meet (m : ℤ) (u v : Line) : Vec × ℤ :=
  ((Off m u*v.v.1 - Off m v*u.v.1,Off m u*v.v.2-Off m v*u.v.2), 2*det u.v v.v)

def shoelace (p q r : Vec × ℤ) := det p.1 q.1*r.2 + det q.1 r.1*p.2 + det r.1 p.1*q.2

theorem meet_on (m : ℤ) (u v : Line) :
    2 * det u.v (meet m u v).1 = Off m u * (meet m u v).2 ∧
    2 * det v.v (meet m u v).1 = Off m v * (meet m u v).2 := by
  simp only [meet,det]
  constructor <;> ring

theorem determinant_identity (m : ℤ) (u v w : Line) :
    shoelace (meet m u v) (meet m v w) (meet m w u) = 2*D m u v w^2 := by
  simp only [shoelace,meet,D,det]
  ring

theorem classification {m : ℤ} {u v w : Line} (hm : 3 ≤ m) (h : Triangle m u v w)
    (eq : maxArea m u v w)
    (vert : X w.v ≤ Y w.v) (reflect : 0 ≤ w.v.2) (ord : u.v.2 ≤ v.v.2) :
    u.v=(1,m-2) ∧ v.v=(1,m) ∧ w.v=(1,m-1) ∧
    ∃ s : ℤ, (s=1 ∨ s= -1) ∧ Off m u = s*height m u.v ∧
       Off m v = s*height m v.v ∧ Off m w = -s*height m w.v := by
  obtain ⟨⟨o,a,b,c⟩,top⟩ := (maximum hm h).2 eq
  have ru := h.first.right
  have rv := h.second.right
  have rw' := h.third.right
  have shape : pattern m (X u.v) (X v.v) (X w.v) (Y u.v) (Y v.v) (Y w.v) := by
    unfold Optimal pattern at o
    unfold pattern; omega
  obtain ⟨ux,vx,wx,wy,p⟩ := shape
  have iu : u.v.1=1 := by unfold X mag at ux;grind
  have iv : v.v.1=1 := by unfold X mag at vx;grind
  have iw : w.v.1=1 := by unfold X mag at wx;grind
  have jw : w.v.2=m-1 := by unfold Y mag at wy;grind
  simp only [minor,det,iu,iv,iw,one_mul,mul_one,jw] at a b c
  unfold mag at a b c
  have ju : u.v.2=m-2 := by grind
  have jv : v.v.2=m := by grind
  refine ⟨Prod.ext iu ju,Prod.ext iv jv,Prod.ext iw jw,?_⟩
  have l : det v.v w.v= -1 := by simp [det,iv,iw,jv,jw]
  have r : det w.v u.v= -1 := by simp [det,iw,iu,jw,ju]
  have t : det u.v v.v=2 := by simp [det,iu,iv,ju,jv]
  have f := offBound h.first
  have g := offBound h.second
  have k := offBound h.third
  simp only [D,total,minor,l,r,t] at top
  have p1 : mag (-1)=1 := by decide
  have p2 : mag 2=2 := by decide
  simp only [p1,p2,one_mul,neg_mul] at top
  have lim (x : ℤ) : x ≤ mag x ∧ -x ≤ mag x := by unfold mag; grind
  have a1 := lim (Off m u)
  have a2 := lim (Off m v)
  have a3 := lim (Off m w)
  unfold mag at top
  split at top
  · exact ⟨1,Or.inl rfl,by rw [one_mul];omega,by rw [one_mul];omega,by rw [neg_mul,one_mul];omega⟩
  exact ⟨-1,Or.inr rfl,by rw [neg_mul,one_mul];omega,by rw [neg_mul,one_mul];omega,
    by rw [neg_neg,one_mul];omega⟩
#print axioms classification
end Resta
