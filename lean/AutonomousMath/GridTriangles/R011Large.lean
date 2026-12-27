import R011Bounds
namespace Resta
set_option maxHeartbeats 2000000

def total (m : ℤ) (u v w : Vec) :=
  minor v w * height m u + minor w u * height m v + minor u v * height m w
def bound (m : ℤ) (u v w : Vec) := 8 * minor v w * minor w u * minor u v * (K m)^2

theorem symm (u v : Vec) : minor u v = minor v u := by
  have e : det u v = -det v u := by unfold det;ring
  unfold minor; rw [e]; unfold mag; grind

theorem maxSum (a b c x y z : ℤ) (h : a*x+b*y = -c*z)
    (ha : mag a=1) (hb : mag b=1) (hc : mag c=1) :
    mag x + mag y + mag z = 2*max (mag x) (max (mag y) (mag z)) := by
  have aux (u v : ℤ) (e : mag u = 1) : u*v=v ∨ u*v= -v := by
    have := sign u
    rcases show u=1 ∨ u= -1 by omega with l|l <;> rw [l] <;> simp
  have aa := aux a x ha
  have bb := aux b y hb
  have cc := aux c z hc
  rw [neg_mul] at h
  unfold mag
  grind (splits := 16)

theorem prodTop (u v w : Vec) (a : minor u v=1) (b : minor w u=1)
    (l : X v ≤ X u) (r : X w ≤ X u) :
    X u * max (Y u) (max (Y v) (Y w)) ≤ X u*Y u + X v*Y v + X w*Y w + 1 := by
  have e : X u * Y v ≤ X u * Y u + 1 := by
    have f := cross_le u v
    rw [a] at f
    linarith only [f,mul_le_mul_of_nonneg_right l (show 0 ≤ Y u from pos _)]
  have g : X u * Y w ≤ X u * Y u + 1 := by
    have f := cross_le u w
    rw [symm u w,b] at f
    linarith only [f,mul_le_mul_of_nonneg_right r (show 0 ≤ Y u from pos _)]
  have zv : 0 ≤ X v*Y v := mul_nonneg (pos _) (pos _)
  have zw : 0 ≤ X w*Y w := mul_nonneg (pos _) (pos _)
  have top : max (Y u) (max (Y v) (Y w)) = Y u ∨ max (Y u) (max (Y v) (Y w)) = Y v ∨
      max (Y u) (max (Y v) (Y w)) = Y w := by omega
  rcases top with h|h|h <;> rw [h] <;> omega

theorem equalCase (m : ℤ) (u v w : Vec) (hm : 14 ≤ m)
    (hu : Inside m u) (hv : Inside m v) (hw : Inside m w)
    (a : minor v w=1) (b : minor w u=1) (c : minor u v=1) :
    total m u v w ^ 2 < bound m u v w := by
  have px : X u + X v + X w = 2*max (X u) (max (X v) (X w)) :=
    maxSum _ _ _ _ _ _ (rel u v w).1 a b c
  have py : Y u + Y v + Y w = 2*max (Y u) (max (Y v) (Y w)) :=
    maxSum _ _ _ _ _ _ (rel u v w).2 a b c
  have pp : max (X u) (max (X v) (X w)) * max (Y u) (max (Y v) (Y w))
      ≤ X u * Y u + X v * Y v + X w * Y w + 1 := by
    by_cases eu : X v ≤ X u ∧ X w ≤ X u
    · rw [max_eq_left (by omega : max (X v) (X w) ≤ X u)]
      exact prodTop u v w c b eu.1 eu.2
    by_cases ev : X w ≤ X v
    · rw [show max (X u) (max (X v) (X w))=X v by omega,
        show max (Y u) (max (Y v) (Y w))=max (Y v) (max (Y w) (Y u)) by omega]
      have := prodTop v w u a c ev (by omega)
      omega
    rw [show max (X u) (max (X v) (X w))=X w by omega,
        show max (Y u) (max (Y v) (Y w))=max (Y w) (max (Y u) (Y v)) by omega]
    have := prodTop w u v b a (by omega) (by omega)
    omega
  have ok (d : Vec) (hd : Inside m d) : 0 ≤ height m d :=
    (support _ _ _ (pos _) (pos _) hd.1 hd.2).1
  simp only [total,bound,a,b,c,one_mul,mul_one]
  exact equalMinors _ _ _ _ _ _ _ _ _ hm (by unfold Inside at *; omega)
    (by unfold Inside at *; omega) px py pp (add_nonneg (add_nonneg (ok u hu) (ok v hv)) (ok w hw))

theorem twiceSum (a b c x y z : ℤ) (h : a*x+b*y = -c*z)
    (ha : mag a=1) (hb : mag b=1) (hc : mag c=2) :
    mag x + mag y = 2*mag z ∨
      ((mag x ≥ 2*mag z ∨ mag y ≥ 2*mag z) ∧ mag x + mag y ≥ 2*mag z+2) := by
  have aux (u v : ℤ) (e : mag u = 1) : u*v=v ∨ u*v= -v := by
    have := sign u
    rcases show u=1 ∨ u= -1 by omega with l|l <;> rw [l] <;> simp
  have aa := aux a x ha
  have bb := aux b y hb
  have cc : c*z = 2*z ∨ c*z = -(2*z) := by
    have := sign c
    rcases show c=2 ∨ c= -2 by omega with l|l <;> rw [l] <;> simp
  rw [neg_mul] at h
  unfold mag
  grind (splits := 16)

theorem unitDvd (u w : Vec) (d : ℤ) (h : minor w u=1)
    (a : d ∣ Y u) (b : d ∣ Y w) : d ∣ 1 := by
  have lift (y : ℤ) (l : d ∣ mag y) : d ∣ y := by
    rcases sign y with e|e <;> rw [e]
    · exact l
    · exact Int.dvd_neg.mpr l
  have e := lift _ a
  have f := lift _ b
  have g : d ∣ det w u := by
    obtain ⟨i,ei⟩ := e
    obtain ⟨j,ej⟩ := f
    refine ⟨w.1*i-j*u.1,?_⟩
    unfold det
    rw [ei,ej];ring
  rcases sign (det w u) with j|j <;> change mag (det w u) = 1 at h <;> rw [j,h] at g
  · exact g
  exact Int.dvd_neg.mp g

def pattern (m a b c p q r : ℤ) :=
  a=1 ∧ b=1 ∧ c=1 ∧ r=m-1 ∧ ((p=m ∧ q=m-2) ∨ (q=m ∧ p=m-2))
def Optimal (m : ℤ) (u v w : Vec) :=
  pattern m (X u) (X v) (X w) (Y u) (Y v) (Y w) ∨
  pattern m (Y u) (Y v) (Y w) (X u) (X v) (X w)

theorem okH {m : ℤ} {u : Vec} (h : Inside m u) :
    0 ≤ height m u ∧ height m u ≤ m^2 ∧ height m u + m*L u ≤ 2*m^2 :=
  support m (X u) (Y u) (pos _) (pos _) h.1 h.2

theorem middle (m : ℤ) (u v w : Vec) (hm : 14 ≤ m)
    (hu : Inside m u) (hv : Inside m v) (hw : Inside m w) (orient : X w ≤ Y w)
    (a : minor v w=1) (b : minor w u=1) (c : minor u v=2) :
    total m u v w ≤ 4*K m ∧ (total m u v w = 4*K m → Optimal m u v w) := by
  simp only [total,a,b,c,one_mul]
  by_cases sm : 2*Y w ≤ m
  · have e := smallMiddle _ _ _ _ _ hm (show 2*X w ≤ m by omega) sm
      (okH hu).2.1 (okH hv).2.1
    change height m u+height m v+2*height m w < 4*K m at e
    exact ⟨e.le, fun h => (e.ne h).elim⟩
  have sx := twiceSum _ _ _ _ _ _ (rel u v w).1 a b c
  have sy := twiceSum _ _ _ _ _ _ (rel u v w).2 a b c
  change X u+X v=2*X w ∨ ((X u ≥ 2*X w ∨ X v ≥ 2*X w) ∧ X u+X v ≥ 2*X w+2) at sx
  change Y u+Y v=2*Y w ∨ ((Y u ≥ 2*Y w ∨ Y v ≥ 2*Y w) ∧ Y u+Y v ≥ 2*Y w+2) at sy
  have p := cross_le u w
  rw [symm,b] at p
  have q := cross_le v w
  rw [a] at q
  have axis (z : X w=0) : Y w ∣ 1 := by
    have zz : w.1=0 := by unfold X mag at z; grind
    have e : Y w * X u = 1 := by
      unfold minor det at b
      rw [zz,zero_mul,zero_sub] at b
      have : mag (-(w.2*u.1)) = mag (w.2*u.1) := by unfold mag; grind
      rw [this,mm] at b
      exact b
    exact ⟨_,e.symm⟩

  have pu := hu.2
  have pv := hv.2
  have sum : Y u + Y v = 2*Y w := by omega
  have div (e : Y w=m) : m ∣ 1 :=
    unitDvd u w m b (by rw [show Y u=m by omega]) (by rw [e])
  have r := largeMiddle m (X w) (Y w) (X u) (Y u) (X v) (Y v)
    hm (by omega) (pos _) hw.2 pu pv (by omega) (.inl sum)
    (by linarith only [p]) (by linarith only [q]) div axis
  refine ⟨r.1,?_⟩
  intro eq
  obtain ⟨ex,ey,alt⟩ := r.2 eq
  have ne : Y u ≠ Y w := by
    intro h
    have d := unitDvd u w (Y w) b (by rw [h]) (dvd_refl _)
    obtain ⟨k,hk⟩ := d
    by_cases a : 1 ≤ k
    · nlinarith only [ey,hm,hk,a]
    nlinarith only [ey,hm,hk,show k ≤ 0 by omega]
  have xu : X u=1 := by omega
  have xv : X v=1 := by
    rw [ex,mul_one] at q
    by_cases e : 2 ≤ X v
    · have h := mul_le_mul_of_nonneg_right e (show 0 ≤ Y w from pos _)
      omega
    omega
  left
  unfold pattern
  omega

def sw (u : Vec) : Vec := (u.2,u.1)
theorem ms (v w : Vec) : minor (sw v) (sw w) = minor v w := by
  rw [symm v w]; unfold minor det sw; simp [mul_comm]
theorem hs (m : ℤ) (u : Vec) : height m (sw u) = height m u := by
  change H m (Y u) (X u) = H m (X u) (Y u)
  unfold H;ring

theorem oriented (m : ℤ) (u v w : Vec) (hm : 14 ≤ m)
    (hu : Inside m u) (hv : Inside m v) (hw : Inside m w)
    (a : minor v w=1) (b : minor w u=1) (c : minor u v=2) :
    total m u v w ≤ 4*K m ∧ (total m u v w = 4*K m → Optimal m u v w) := by
  by_cases xy : X w ≤ Y w
  · exact middle m u v w hm hu hv hw xy a b c
  have h := middle m (sw u) (sw v) (sw w) hm ⟨hu.2,hu.1⟩ ⟨hv.2,hv.1⟩
    ⟨hw.2,hw.1⟩ (show Y w ≤ X w by omega) ((ms v w).trans a) ((ms w u).trans b)
    ((ms u v).trans c)
  have e : total m (sw u) (sw v) (sw w) = total m u v w := by simp only [total,ms,hs]
  rw [e] at h
  exact ⟨h.1,fun z => (h.2 z).symm⟩

def Valid (m : ℤ) (u v w : Vec) :=
  total m u v w ^ 2 ≤ bound m u v w ∧
  (total m u v w ^ 2 = bound m u v w → Optimal m u v w ∧ minor v w=1 ∧ minor w u=1 ∧ minor u v=2)

theorem large (m : ℤ) (u v w : Vec) (hm : 14 ≤ m)
    (hu : Inside m u) (hv : Inside m v) (hw : Inside m w) (pu : Primitive u)
    (a : 1 ≤ minor v w) (ab : minor v w ≤ minor w u) (bc : minor w u ≤ minor u v) :
    Valid m u v w := by
  have t0 : 0 ≤ total m u v w := by
    unfold total
    exact add_nonneg (add_nonneg (mul_nonneg (pos _) (okH hu).1)
      (mul_nonneg (pos _) (okH hv).1)) (mul_nonneg (pos _) (okH hw).1)
  by_cases big : 2 ≤ minor w u ∨ 3 ≤ minor u v
  · have e : total m u v w ^ 2 < bound m u v w := by
      apply smallArea _ _ _ _ _ hm a ab bc (fun h g => exception u v w pu h g (by omega)) big t0
      · unfold total
        linarith only [mul_le_mul_of_nonneg_left (okH hu).2.1 (show 0 ≤ minor v w from pos _),
          mul_le_mul_of_nonneg_left (okH hv).2.1 (show 0 ≤ minor w u from pos _),
          mul_le_mul_of_nonneg_left (okH hw).2.1 (show 0 ≤ minor u v from pos _)]
      · have h : height m w ≤ m * L w := by
          unfold height H L
          linarith only [mul_nonneg (show 0 ≤ X w from pos _) (show 0 ≤ Y w from pos _)]
        unfold total
        linarith only [mul_le_mul_of_nonneg_left (okH hu).2.2 (show 0 ≤ minor v w from pos _),
          mul_le_mul_of_nonneg_left (okH hv).2.2 (show 0 ≤ minor w u from pos _),
          mul_le_mul_of_nonneg_left h (show 0 ≤ minor u v from pos _),
          mul_le_mul_of_nonneg_left (weighted u v w) (show 0 ≤ m by omega)]
    exact ⟨e.le,fun h => (e.ne h).elim⟩
  have h1 : minor v w=1 := by omega
  have h2 : minor w u=1 := by omega
  by_cases one : minor u v=1
  · have e := equalCase m u v w hm hu hv hw h1 h2 one
    exact ⟨e.le,fun h => (e.ne h).elim⟩
  have h3 : minor u v=2 := by omega
  obtain ⟨le,eq⟩ := oriented m u v w hm hu hv hw h1 h2 h3
  have e : bound m u v w = (4*K m)^2 := by unfold bound;rw [h1,h2,h3];ring
  unfold Valid; rw [e]
  refine ⟨pow_le_pow_left₀ t0 le 2,fun h => ⟨eq ?_,h1,h2,h3⟩⟩
  have f := mul_eq_zero.mp (show (total m u v w-4*K m)*(total m u v w+4*K m)=0 by linarith only [h])
  omega

#print axioms large
end Resta
