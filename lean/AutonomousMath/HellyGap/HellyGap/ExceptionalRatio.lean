import HellyGap.Exceptional
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Data.Nat.Log

/-! # The logarithmic dependence on the ratio of radii

The scale parameter `n` bounds the ratio of radii by `2^n`. We work
with integer radii throughout, using `(b+1)/2` for the upper half of
an integer radius. The explicit constants below are upper bounds.
-/

namespace HellyGap

variable {V I : Type} {G : SimpleGraph V} {a b c h n : ℕ}

/-- Error at the one-exception step after at most `n` halvings. -/
def stepError (h n : ℕ) := (7*n + 2) * (h + 1)

private theorem stepError_base (h n : ℕ) : 2 * (h+1) ≤ stepError h n :=
  Nat.mul_le_mul_right _ (by omega : 2 ≤ 7*n+2)

private theorem stepError_succ (h n : ℕ) :
    stepError h (n+1) = stepError h n + 7 * (h+1) := by
  unfold stepError
  rw [show 7*(n+1)+2 = (7*n+2)+7 by omega, Nat.add_mul]

private theorem ExceptionalAt.weaken {h' : ℕ} (H : ExceptionalAt G a b h)
    (le : h ≤ h') : ExceptionalAt G a b h' := by
  intro I x z hxx hxz
  obtain ⟨y, hy, hz⟩ := H x z hxx hxz
  exact ⟨y, fun i => (hy i).trans (Nat.add_le_add_left le b),
    hz.trans (Nat.add_le_add_left le a)⟩

/-- Use the equal-radius test on the ordinary centers together with `z`. -/
private theorem together (H : EqualRadius G h) (x : I → V) (z : V) (b : ℕ)
    (hxx : ∀ i j, G.dist (x i) (x j) ≤ b + b)
    (hxz : ∀ i, G.dist (x i) z ≤ b + b) :
    ∃ y, (∀ i, G.dist (x i) y ≤ b + h) ∧ G.dist z y ≤ b + h := by
  let f : Option I → V := fun i => Option.elim i z x
  have hd : ∀ i j, G.dist (f i) (f j) ≤ b + b := by
    rintro (_|i) (_|j)
    · simp
    · rw [SimpleGraph.dist_comm]; exact hxz j
    · exact hxz i
    · exact hxx i j
  obtain ⟨y, hy⟩ := H f b hd
  exact ⟨y, fun i => hy (some i), hy none⟩

/-- When the exceptional radius is between one and three times the
ordinary radius, move an approximate center toward the exception. -/
theorem comparable_exception (hg : G.Connected) (H : EqualRadius G h)
    (lo : b ≤ a) (hi : a ≤ 3*b) : ExceptionalAt G a b (2*(h+1)) := by
  intro I x z hxx hxz
  let s := (a+b+1)/2
  obtain ⟨v, hv, hz⟩ := together H x z s
    (fun i j => (hxx i j).trans (by unfold s; omega))
    (fun i => (hxz i).trans (by unfold s; omega))
  rw [SimpleGraph.dist_comm] at hz
  obtain ⟨u, hvu, hzu⟩ := split_distance hg (p := v) (q := z)
    (a := s+h-(a-b)) (b := a-b) (by omega)
  have hxu (i : I) : G.dist (x i) u ≤ b+h+1 + (b+h+1) := by
    exact (hg.dist_triangle.trans (Nat.add_le_add (hv i) hvu)).trans (by unfold s; omega)
  obtain ⟨y, hy, hu⟩ := together H x u (b+h+1)
    (fun i j => (hxx i j).trans (by omega)) hxu
  exact ⟨y, fun i => (hy i).trans (by omega),
    (hg.dist_triangle.trans (Nat.add_le_add hzu hu)).trans (by omega)⟩

/-- Adding a common offset can only improve a ratio bound. -/
private theorem ratio_shift (le : a ≤ 2^n * b) (s : ℕ) : a+s ≤ 2^n * (b+s) := by
  have pos : 1 ≤ 2^n := Nat.pow_pos (by decide)
  rw [Nat.mul_add]
  exact Nat.add_le_add le (Nat.le_mul_of_pos_left s pos)

private theorem ratio_double (n a : ℕ) : 2^(n+1) * a = 2 * (2^n * a) := by
  rw [Nat.pow_succ, Nat.mul_comm (2^n), Nat.mul_assoc]

/-- A very large exception is replaced by an approximate center.
The new exceptional radius is at most half the old one. -/
private theorem large_exception (H : EqualRadius G h) (hg : G.Connected)
    (big : 3*b < a) (hi : a ≤ 2^(n+1)*b)
    (ih : ∀ a' b', a' ≤ 2^n*b' → b' ≤ 2^n*a' → ExceptionalAt G a' b' (stepError h n)) :
    ExceptionalAt G a b (stepError h (n+1)) := by
  intro I x z hxx hxz
  rw [stepError_succ]
  by_cases small : b ≤ 2*h+1
  · by_cases hi : Nonempty I
    · obtain ⟨i⟩ := hi
      refine ⟨x i, fun j => (hxx j i).trans (by omega), ?_⟩
      rw [SimpleGraph.dist_comm]
      exact (hxz i).trans (by omega)
    · exact ⟨z, fun i => (hi ⟨i⟩).elim, by simp⟩
  let s := (a+b+1)/2
  obtain ⟨v, hv, hz⟩ := together H x z s
    (fun i j => (hxx i j).trans (by unfold s; omega))
    (fun i => (hxz i).trans (by unfold s; omega))
  let a' := s+h-b
  have low : b ≤ a' := by unfold a' s; omega
  have high : a' ≤ 2^n*b := by
    rw [ratio_double] at hi
    unfold a' s
    omega
  have low' : b ≤ 2^n*a' :=
    low.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
  obtain ⟨y, hy, hvy⟩ := ih a' b high low' x v hxx
    (fun i => (hv i).trans (by unfold a'; omega))
  exact ⟨y, fun i => (hy i).trans (by omega),
    (hg.dist_triangle.trans (Nat.add_le_add hz hvy)).trans (by unfold a' s; omega)⟩

/-- For a smaller exception, replace each ordinary center by a solution
of a three-ball problem. The new ordinary radius is halved up to the
same additive error that is added to the exceptional radius. -/
private theorem small_exception (hg : G.Connected) (H : EqualRadius G h)
    (small : a < b) (hi : b ≤ 2^(n+1)*a)
    (ih : ∀ a' b', a' ≤ 2^n*b' → b' ≤ 2^n*a' → ExceptionalAt G a' b' (stepError h n)) :
    ExceptionalAt G a b (stepError h (n+1)) := by
  intro I x z hxx hxz
  rw [stepError_succ]
  obtain ⟨v, hv, hz⟩ := together H x z b hxx
    (fun i => (hxz i).trans (by omega))
  let s := (b+1)/2 + h
  let B := (b+1)/2 + 3*(h+1)
  let A := a + 3*(h+1)
  have part (i : I) : ∃ p, G.dist (x i) p ≤ B ∧ G.dist v p ≤ B ∧ G.dist z p ≤ a+B := by
    have com : ExceptionalAt G (a+s) s (2*(h+1)) :=
      comparable_exception hg H (by omega) (by unfold s; omega)
    obtain ⟨p, hp, vp, zp⟩ := ExceptionalAt.triple com
      (p := x i) (q := v) (z := z) ((hv i).trans (by unfold s; omega))
      ((hxz i).trans (by unfold s; omega))
      (by rw [SimpleGraph.dist_comm]; exact hz.trans (by unfold s; omega))
    unfold B s at *
    exact ⟨p, by omega, by omega, by omega⟩
  choose p hp vp zp using part
  have diam (i j : I) : G.dist (p i) (p j) ≤ B + B := by
    apply (hg.dist_triangle (v := v)).trans
    rw [SimpleGraph.dist_comm (u := p i)]
    exact Nat.add_le_add (vp i) (vp j)
  have hnew : ExceptionalAt G A B (stepError h n) := by
    rcases le_total B A with le | le
    · exact ExceptionalAt.weaken
        (comparable_exception hg H le (by unfold A B; omega)) (stepError_base h n)
    · have bound : (b+1)/2 ≤ 2^n*a := by rw [ratio_double] at hi; omega
      exact @ih A B (le.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))))
        (ratio_shift bound _)
  obtain ⟨y, hy, hzy⟩ := hnew p z diam
    (fun i => by rw [SimpleGraph.dist_comm]; exact (zp i).trans (by unfold A; omega))
  refine ⟨y, fun i => ?_, hzy.trans (by unfold A; omega)⟩
  exact (hg.dist_triangle.trans (Nat.add_le_add (hp i) (hy i))).trans (by unfold B; omega)

/-- Lemma 3.1 for integer radii. The two inequalities allow either
orientation of the exceptional radius. -/
theorem exceptional_ratio (hg : G.Connected) (H : EqualRadius G h) (n : ℕ)
    (hi : a ≤ 2^n*b) (lo : b ≤ 2^n*a) : ExceptionalAt G a b (stepError h n) := by
  induction n generalizing a b with
  | zero =>
    simp only [Nat.pow_zero, Nat.one_mul] at hi lo
    exact ExceptionalAt.weaken (comparable_exception hg H lo (by omega)) (stepError_base h 0)
  | succ n ih =>
    by_cases small : a < b
    · exact small_exception hg H small lo (fun _ _ ha hb => ih ha hb)
    by_cases big : 3*b < a
    · exact large_exception H hg big hi (fun _ _ ha hb => ih ha hb)
    exact ExceptionalAt.weaken (comparable_exception hg H (by omega) (by omega))
      (stepError_base h (n+1))

/-- Carry the same ratio through both stages of the three-ball argument.
For nearby large radii we first balance them, so a tiny difference of
radii never appears as the exceptional radius in a recursive call. -/
theorem triple_ratio (hg : G.Connected) (H : EqualRadius G h) (n : ℕ)
    {p q z : V} (hab : a ≤ b) (hbc : b ≤ c) (ratio : c ≤ 2^n*a)
    (hpq : G.dist p q ≤ a+b) (hpz : G.dist p z ≤ a+c) (hqz : G.dist q z ≤ b+c) :
    ∃ y, G.dist p y ≤ a + (4*stepError h n+1) ∧
      G.dist q y ≤ b + (4*stepError h n+1) ∧ G.dist z y ≤ c + (4*stepError h n+1) := by
  let E := stepError h n
  have hqp := hpq
  rw [SimpleGraph.dist_comm] at hqp
  have ordered (s : ℕ) : ExceptionalAt G (a+s) (b+s) E :=
    exceptional_ratio hg H n
      ((Nat.add_le_add_right hab s).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))))
      (ratio_shift (hbc.trans ratio) s)
  have mid : ∃ v, G.dist p v ≤ a+b+2*E+1 ∧ G.dist q v ≤ 2*b+2*E+1 ∧
      G.dist z v ≤ c-b+E := by
    by_cases far : 3*b ≤ c
    · obtain ⟨v, hqv, hzv⟩ := split_distance hg (p := q) (q := z)
        (a := b-a) (b := c+a) (by omega)
      have comp : ExceptionalAt G (c-b) (a+b) E :=
        exceptional_ratio hg H n
          ((by omega : c-b ≤ c).trans (ratio.trans (Nat.mul_le_mul_left _ (by omega))))
          ((by omega : a+b ≤ c).trans (ratio.trans (Nat.mul_le_mul_left _ (by omega))))
      have hpv := hg.dist_triangle.trans (Nat.add_le_add hpq hqv)
      rw [SimpleGraph.dist_comm] at hzv
      obtain ⟨y, hpy, hvy, hzy⟩ := ExceptionalAt.triple comp (p := p) (q := v) (z := z)
        (by omega) (by omega) (by omega)
      have hqy := hg.dist_triangle.trans (Nat.add_le_add hqv hvy)
      exact ⟨y, by omega, by omega, hzy⟩
    · let s := (c-b+1)/2
      have hzp := hpz
      rw [SimpleGraph.dist_comm] at hzp
      obtain ⟨u, hqu, hzu, hpu⟩ := ExceptionalAt.triple (@ordered s) (p := q) (q := z) (z := p)
        (by unfold s; omega) (by omega) (by unfold s; omega)
      rw [SimpleGraph.dist_comm] at hzu
      obtain ⟨v, huv, hzv⟩ := split_distance hg (p := u) (q := z)
        (a := b+s+E-(c-b)) (b := c-b) (by omega)
      have hpv := hg.dist_triangle.trans (Nat.add_le_add hpu huv)
      have hqv := hg.dist_triangle.trans (Nat.add_le_add hqu huv)
      unfold s at *
      exact ⟨v, by omega, by omega, by omega⟩
  obtain ⟨v, hpv, hqv, hzv⟩ := mid
  rw [SimpleGraph.dist_comm] at hpv
  obtain ⟨y, hqy, hvy, hpy⟩ := ExceptionalAt.triple (@ordered (2*E+1))
    (p := q) (q := v) (z := p) (by omega) (by omega) (by omega)
  have hzy := hg.dist_triangle.trans (Nat.add_le_add hzv hvy)
  unfold E at *
  exact ⟨y, by omega, by omega, by omega⟩

/-- Price of solving all the rows and then their common equal-radius test.
This is affine in the number of times the allowed ratio doubles. -/
def ratioError (h n : ℕ) :=
  2 * (4*stepError h (n+1) + 1 + 2*stepError h (n+2) + h) + 2

theorem ratioError_le (h n : ℕ) : ratioError h n ≤ (84*n + 140)*(h+1) := by
  unfold ratioError stepError
  rw [show 7*(n+1)+2 = 7*n+9 by omega,
    show 7*(n+2)+2 = 7*n+16 by omega]
  simp only [Nat.add_mul, Nat.mul_assoc]
  omega

/-- The integer version of Theorem 3.3. The lower bound on the radii
need not be attained. -/
theorem radius_ratio (hg : G.Connected) (H : EqualRadius G h) (n : ℕ)
    (x : I → V) (r : I → ℕ) (minR : ∀ i, a ≤ r i) (maxR : ∀ i, r i ≤ 2^n*a)
    (comp : ∀ i j, G.dist (x i) (x j) ≤ r i + r j) :
    ∃ y, ∀ i, G.dist (x i) y ≤ r i + ratioError h n := by
  obtain ⟨t, w, hw, ht, least⟩ := least_error hg x r comp
  let l := max t ((a+1)/2)
  let e := 4*stepError h (n+1) + 1
  let row := stepError h (n+2)
  suffices goal : t ≤ 2*(e + 2*row + h) + 2 from
    ⟨w, fun i => (hw i).trans (Nat.add_le_add_left goal _)⟩
  by_cases small : l ≤ e
  · unfold l at small
    omega
  have ll (i : I) : l ≤ r i := by
    have := minR i
    have := ht i
    unfold l
    omega
  have high (i : I) : r i ≤ 2^(n+1)*l := by
    apply (maxR i).trans
    rw [Nat.pow_succ, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by unfold l; omega)
  have near (i : I) : G.dist w (x i) ≤ l + r i := by
    rw [SimpleGraph.dist_comm]
    exact (hw i).trans (by unfold l; omega)
  have triples (i j : I) : ∃ p, G.dist w p ≤ l+e ∧ G.dist (x i) p ≤ r i+e ∧
      G.dist (x j) p ≤ r j+e := by
    rcases le_total (r i) (r j) with ij | ji
    · exact triple_ratio hg H _ (ll i) ij (high j) (near i) (near j) (comp i j)
    · obtain ⟨p, hp, hj, hi⟩ :=
        triple_ratio hg H _ (ll j) ji (high i) (near j) (near i) (comp j i)
      exact ⟨p, hp, hi, hj⟩
  let u := fun i => max (r i-l) ((l+1)/2)
  have rows (i : I) : ExceptionalAt G (u i) (l+e) row := by
    have low : u i ≤ r i := by have := ll i; unfold u; omega
    apply exceptional_ratio hg H (n+2)
    · exact low.trans ((high i).trans (by
        rw [ratio_double (n+1)]
        have m := Nat.mul_le_mul_left (2^(n+1)) (Nat.le_add_right l e)
        omega))
    · rw [ratio_double, ratio_double]
      have m : u i ≤ 2^n * u i := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
      unfold u at *
      omega
  obtain ⟨y, hy⟩ := reduce_to_equal hg x r u w l e row h
    (by intro i; unfold u; omega) triples rows H
  have le : t ≤ t/2 + 1 + e + 2*row + h := by
    apply least
    refine ⟨y, fun i => (hy i).trans ?_⟩
    have := ht i
    have := minR i
    unfold u l
    omega
  omega

/-- A dyadic diameter bound. Tiny radii are handled by using their own
center. Radii beyond the diameter bound can be truncated uniformly. -/
theorem dyadic_upper (hg : G.Connected) (H : EqualRadius G h) (n : ℕ)
    (diam : ∀ p q, G.dist p q ≤ 2^n*(h+1)) :
    AllRadii G ((84*n+140)*(h+1)) := by
  intro I x r comp
  by_cases short : ∃ i, r i ≤ h
  · obtain ⟨i, hi⟩ := short
    refine ⟨x i, fun j => (comp j i).trans ?_⟩
    have big : h+1 ≤ (84*n+140)*(h+1) :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  let M := 2^n*(h+1)
  let r' : I → ℕ := fun i => min (r i) M
  have low (i : I) : h+1 ≤ r' i :=
    le_min (Nat.lt_of_not_ge (fun hi => short ⟨i, hi⟩))
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
  have capped (i j : I) : G.dist (x i) (x j) ≤ r' i + r' j := by
    have bound : G.dist (x i) (x j) ≤ M := diam _ _
    have := comp i j
    unfold r'
    omega
  obtain ⟨y, hy⟩ := radius_ratio hg H n x r' low (fun _ => min_le_right _ _) capped
  exact ⟨y, fun i => (hy i).trans (Nat.add_le_add (min_le_left _ _) (ratioError_le h n))⟩

/-- The number of doublings needed to reach `D` from scale `h+1`. -/
def doublings (h D : ℕ) := Nat.clog 2 ((D+h)/(h+1))

theorem doublings_spec (h D : ℕ) : D ≤ 2^(doublings h D)*(h+1) := by
  have hle : (D+h)/(h+1) ≤ 2^(doublings h D) :=
    Nat.le_pow_clog (by decide : 1 < 2) _
  have lt := (Nat.div_lt_iff_lt_mul (Nat.succ_pos h)).mp (Nat.lt_succ_of_le hle)
  rw [Nat.succ_mul] at lt
  change D+h < 2^(doublings h D)*(h+1)+(h+1) at lt
  omega

variable [Finite V]

/-- Logarithmic upper bound in terms of the diameter, with linear
dependence on the equal-radius bound outside the logarithm. -/
theorem helly_gap_diameter (hg : G.Connected) (H : EqualRadius G h) :
    hellyGap G ≤ min G.diam ((84*doublings h G.diam + 140)*(h+1)) := by
  have := hg.nonempty
  have diam (p q : V) : G.dist p q ≤ G.diam :=
    SimpleGraph.dist_le_diam ((SimpleGraph.connected_iff_ediam_ne_top).mp hg)
  apply le_min
  · apply hellyGap_le
    intro I x r _
    obtain ⟨v⟩ := hg.nonempty
    exact ⟨v, fun i => (diam (x i) v).trans (Nat.le_add_left _ _)⟩
  · exact hellyGap_le (dyadic_upper hg H _ (fun p q => (diam p q).trans (doublings_spec _ _)))

/-- The order bound, with no externally supplied bound on the equal-radius gap. -/
theorem helly_gap_order (hg : G.Connected) :
    hellyGap G ≤ (84*doublings (equalGap G) (Nat.card V) + 140)*(equalGap G+1) :=
  hellyGap_le (dyadic_upper hg (equalGap_spec hg) _
    (fun p q => (dist_lt_order hg p q).le.trans (doublings_spec _ _)))

end HellyGap
