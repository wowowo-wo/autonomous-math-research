import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
namespace Resta

def K (m : ℤ) := (m-1)^2+1

theorem strict (m : ℤ) (hm : 14 ≤ m) : 3*m^4 < 4*K m ^ 2 := by
  have a : 0 ≤ m-14 := by omega
  have b := mul_nonneg (sq_nonneg (m-14)) a
  have c := sq_nonneg ((m-14)^2)
  unfold K
  linarith only [a,sq_nonneg (m-14),b,c]

def H (m x y : ℤ) := m*(x+y)-2*x*y

theorem support (m x y : ℤ) (x0 : 0 ≤ x) (y0 : 0 ≤ y)
    (xm : x ≤ m) (ym : y ≤ m) : 0 ≤ H m x y ∧ H m x y ≤ m^2 ∧
    H m x y + m*(x+y) ≤ 2*m^2 := by
  unfold H
  have p := mul_nonneg (sub_nonneg.mpr xm) (sub_nonneg.mpr ym)
  have q := mul_nonneg x0 y0
  have r := mul_nonneg (sub_nonneg.mpr xm) y0
  have s := mul_nonneg (sub_nonneg.mpr ym) x0
  constructor
  · linarith
  constructor <;> linarith

theorem ratio (a b c : ℤ) (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (exc : a=1 → b=c → b=1) (big : 2 ≤ b ∨ 3 ≤ c) :
    (min (a+b+c) (2*(a+b)))^2 ≤ 6*a*b*c := by
  have ab : 0 < a*b := mul_pos (by omega) (by omega)
  by_cases far : a+b ≤ c
  · rw [min_eq_right (by omega)]
    have e : 2*(a+b) ≤ 3*a*b ∨ (a=1 ∧ b=1) := by
      by_cases hb : b=1
      · right; omega
      left
      linarith [show b ≥ 2 by omega,mul_nonneg (show 0 ≤ a-1 by omega) (show 0 ≤ b-2 by omega)]
    rcases e with e | ⟨ea,eb⟩
    · linarith only [mul_le_mul_of_nonneg_right e (show 0 ≤ a+b by omega),
        mul_le_mul_of_nonneg_left far ab.le]
    · subst a b; linarith [show 3 ≤ c by omega]
  rw [min_eq_left (by omega)]
  have a2 : 2 ≤ a := by omega
  have e := pow_le_pow_left₀ (show 0 ≤ a+b+c by omega)
    (show a+b+c ≤ 2*b+c by omega) 2
  have f := mul_nonneg (show 0 ≤ c-b by omega) (show 0 ≤ 4*b-c by omega)
  have g := mul_nonneg (show 0 ≤ 6*a-9 by omega)
    (mul_nonneg (show 0 ≤ b by omega) (show 0 ≤ c by omega))
  linarith only [e,f,g]

theorem smallArea (a b c m T : ℤ) (hm : 14 ≤ m) (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (exc : a=1 → b=c → b=1) (big : 2 ≤ b ∨ 3 ≤ c)
    (ht : 0 ≤ T) (h1 : T ≤ (a+b+c)*m^2) (h2 : T ≤ 2*(a+b)*m^2) :
    T^2 < 8*a*b*c*(K m)^2 := by
  have bnd : T ≤ min (a+b+c) (2*(a+b))*m^2 := by
    by_cases u : a+b+c ≤ 2*(a+b)
    · rwa [min_eq_left u]
    rwa [min_eq_right (by omega)]
  have r := ratio a b c ha hab hbc exc big
  have p : 0 < a*b*c := mul_pos (mul_pos (by omega) (by omega)) (by omega)
  linarith only [pow_le_pow_left₀ ht bnd 2, mul_le_mul_of_nonneg_right r (sq_nonneg (m^2)),
    mul_lt_mul_of_pos_left (strict m hm) p]

theorem equalMinors (m x y u p v q X Y : ℤ) (hm : 14 ≤ m)
    (X0 : X ≤ m) (Y0 : Y ≤ m) (sx : x+u+v = 2*X) (sy : y+p+q = 2*Y)
    (prod : X*Y ≤ x*y+u*p+v*q+1) (h : 0 ≤ H m x y + H m u p + H m v q) :
    (H m x y + H m u p + H m v q)^2 < 8*(K m)^2 := by
  have lim : H m x y + H m u p + H m v q ≤ 2*m^2+2 := by
    unfold H
    linarith only [prod,mul_nonneg (sub_nonneg.mpr X0) (sub_nonneg.mpr Y0),
      congrArg (fun z => m*z) sx,congrArg (fun z => m*z) sy]
  have h2 : 196 ≤ m^2 := by nlinarith
  linarith only [strict m hm,pow_le_pow_left₀ h lim 2,h2,
    mul_nonneg (show 0 ≤ m^2-196 by omega) (sq_nonneg m)]

theorem smallMiddle (m x y a b : ℤ) (hm : 14 ≤ m)
    (hx : 2*x ≤ m) (hy : 2*y ≤ m) (ha : a ≤ m^2) (hb : b ≤ m^2) :
    a + b + 2*H m x y < 4*K m := by
  unfold K H
  linarith only [hm,mul_nonneg (show 0 ≤ m-2*x by omega) (show 0 ≤ m-2*y by omega),
    ha,hb,sq_nonneg (m-14)]

theorem opposite (x y p u : ℤ) (hy : 1 ≤ y) (hx : 1 ≤ x)
    (a : u > x) (b : p < y) (e : u*y ≤ x*p+1) : False := by
  linarith only [hx,hy,e,mul_le_mul_of_nonneg_right (show x+1 ≤ u by omega)
    (show 0 ≤ y by omega),mul_le_mul_of_nonneg_left (show p ≤ y-1 by omega)
    (show 0 ≤ x by omega)]

theorem largeMiddle (m x y u p v q : ℤ) (hm : 14 ≤ m) (hy : m < 2*y)
    (hx : 0 ≤ x) (ym : y ≤ m) (pm : p ≤ m) (qm : q ≤ m)
    (sx : u+v = 2*x ∨ u+v ≥ 2*x+2)
    (sy : p+q = 2*y ∨ p ≥ 2*y ∨ q ≥ 2*y)
    (e1 : u*y ≤ x*p+1)
    (e3 : v*y ≤ x*q+1)
    (div : y=m → m ∣ (1:ℤ)) (axis : x=0 → y ∣ (1:ℤ)) :
    let z := H m u p + H m v q + 2*H m x y
    z ≤ 4*K m ∧ (z = 4*K m → x=1 ∧ y=m-1 ∧ (u=x ∨ p=y)) := by
  have nodiv (r : ℤ) (r2 : 2 ≤ r) (h : r ∣ (1:ℤ)) : False := by
    obtain ⟨k,hk⟩ := h
    by_cases pos : 1 ≤ k
    · nlinarith
    nlinarith [show k ≤ 0 by omega]
  have yl : y ≤ m-1 := by
    have : y ≠ m := fun h => nodiv m (by omega) (div h)
    omega
  have xl : 1 ≤ x := by
    have : x ≠ 0 := fun h => nodiv y (by omega) (axis h)
    omega
  have ysum : p+q=2*y := by omega
  have xsum : u+v=2*x := by
    rcases sx with a|a
    · exact a
    exfalso
    linarith only [e1,e3,mul_le_mul_of_nonneg_right a (show 0 ≤ y by omega),
      congrArg (fun z => x*z) ysum,show 2 ≤ y by omega]
  have corr : 0 ≤ (u-x)*(p-y) := by
    by_cases a : u>x
    · have : p≥y := by
        apply Classical.byContradiction; intro t
        have b : p < y := by omega
        exact opposite x y p u (by omega) xl a b e1
      exact mul_nonneg (by omega) (by omega)
    by_cases b : p>y
    · have : u=x := by
        have z : ¬ v>x := fun h => opposite x y q v (by omega) xl h (by omega) e3
        omega
      rw [this]; simp
    exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have eq : 4*K m - (H m u p + H m v q + 2*H m x y) =
      4*((x-1)*(2*y-m) + (m-2)*(m-1-y) + (u-x)*(p-y)) := by
    rw [show v=2*x-u by omega,show q=2*y-p by omega]
    unfold K H
    ring
  have l := mul_nonneg (show 0 ≤ x-1 by omega) (show 0 ≤ 2*y-m by omega)
  have r := mul_nonneg (show 0 ≤ m-2 by omega) (show 0 ≤ m-1-y by omega)
  dsimp
  refine ⟨by omega,?_⟩
  intro h
  have a := mul_eq_zero.mp (show (x-1)*(2*y-m)=0 by omega)
  have b := mul_eq_zero.mp (show (m-2)*(m-1-y)=0 by omega)
  have c := mul_eq_zero.mp (show (u-x)*(p-y)=0 by omega)
  omega

def mag (x : ℤ) := if x < 0 then -x else x
theorem pos (x : ℤ) : 0 ≤ mag x := by unfold mag; split <;> omega
theorem sign (x : ℤ) : x = mag x ∨ x = -mag x := by unfold mag; split <;> omega
theorem mm (x y : ℤ) : mag (x*y) = mag x * mag y := by
  unfold mag
  split <;> split <;> split <;> nlinarith
theorem sub (x y : ℤ) : mag x ≤ mag (x-y) + mag y := by unfold mag; grind
theorem ma (x y : ℤ) : mag (x+y) ≤ mag x + mag y := by unfold mag; grind

abbrev Vec := ℤ × ℤ
def det (u v : Vec) := u.1*v.2-u.2*v.1
def X (u : Vec) := mag u.1
def Y (u : Vec) := mag u.2
def L (u : Vec) := X u + Y u
def height (m : ℤ) (u : Vec) := H m (X u) (Y u)
def minor (u v : Vec) := mag (det u v)
def Primitive (u : Vec) := ∀ d : ℤ, d ∣ u.1 → d ∣ u.2 → d ∣ 1
def Inside (m : ℤ) (u : Vec) := X u ≤ m ∧ Y u ≤ m

theorem cross_le (u v : Vec) : X u * Y v ≤ minor u v + Y u * X v := by
  unfold X Y minor det
  rw [← mm,← mm]
  exact sub _ _

theorem rel (u v w : Vec) :
    det v w*u.1 + det w u*v.1 = -det u v*w.1 ∧
    det v w*u.2 + det w u*v.2 = -det u v*w.2 := by
  unfold det; constructor <;> ring

theorem md (a b c x y z : ℤ) (e : a*x+b*y = -c*z) :
    mag c * mag z ≤ mag a * mag x + mag b * mag y := by
  rw [← mm,← mm,← mm,show c*z= -(a*x+b*y) by linarith]
  have h := ma (a*x) (b*y)
  have neg (i : ℤ) : mag (-i) = mag i := by unfold mag; grind
  rwa [neg]

theorem weighted (u v w : Vec) :
    minor u v * L w ≤ minor v w * L u + minor w u * L v := by
  obtain ⟨h,g⟩ := rel u v w
  unfold minor L X Y
  linarith only [md _ _ _ _ _ _ h, md _ _ _ _ _ _ g]

theorem exception (u v w : Vec) (p : Primitive u)
    (a : minor v w=1) (bc : minor w u=minor u v) (b : 1 ≤ minor w u) : minor w u = 1 := by
  have l (x y z : ℤ) (e : det v w*x + det w u*y = -det u v*z) : minor w u ∣ x := by
    have av : det v w = 1 ∨ det v w = -1 := by unfold minor mag at a; grind
    have fl : det u v = minor w u ∨ det u v = -minor w u := by rw [bc]; exact sign _
    have fr := sign (det w u)
    change det w u = minor w u ∨ det w u = -minor w u at fr
    rcases av with h|h <;> rcases fr with f|f <;> rcases fl with g|g <;>
      rw [h,f,g] at e <;> first
      | exact ⟨-z-y,by linarith⟩
      | exact ⟨z-y,by linarith⟩
      | exact ⟨-z+y,by linarith⟩
      | exact ⟨z+y,by linarith⟩
  obtain ⟨d,hd⟩ := p _ (l _ _ _ (rel u v w).1) (l _ _ _ (rel u v w).2)
  by_cases e : d ≥ 1
  · nlinarith
  nlinarith [show d ≤ 0 by omega]

end Resta
