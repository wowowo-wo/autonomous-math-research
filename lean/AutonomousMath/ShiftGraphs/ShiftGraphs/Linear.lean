import ShiftGraphs.Track
import ShiftGraphs.Greedy
import ShiftGraphs.Combine
import ShiftGraphs.Classification

/-! # Linear control on the tail of a family -/
namespace ShiftGraphs
variable {A : Type} {D : A → A → Prop} {n M b s r : ℕ}

theorem color_periodic (hs : Serial D) (hn : 2*M+4*s+b*b < n)
    (hn' : 19*s < n) (hb : b ≤ s) :
    ∃ c, On D n s (76*s) (Periodic n M b) c := by
  classical
  let P := Periodic (A := A) n M b
  let phase (x : Word A) (h : P x) := Classical.choice (phase_exists (by omega : 2*M < n) h)
  let c : Word A → Fin 2 := fun x => if hx : P x then
    band s (((phase x hx).L:ℤ) - (phase x hx).R) else 0
  refine ⟨c, ?_⟩
  intro x y vx hx chain
  have key : Valid D n y ∧ ∃ hy : P y, ∃ e, Track s (phase x hx) (phase y hy) e := by
    induction chain with
    | refl => exact ⟨vx,hx,0,.refl _⟩
    | @tail y z _ step ih =>
      obtain ⟨_,hy,e,t⟩ := ih
      obtain ⟨⟨l,d,hl,p⟩,eq,hz⟩ := step
      have hz' : P z := hz
      simp only [c, dite_eq_left hy, dite_eq_left hz'] at eq
      exact ⟨p.valid.2,hz,e+d,t.step (phase z hz) hn p hl eq⟩
  obtain ⟨vy,hy,e,t⟩ := key
  exact t.close hs vx vy hn' hb

theorem color_other {H K p : ℕ} {c : Word A → Fin K} (hs : Serial D) (hr : 1 ≤ r)
    (hb : b = 4*r) (hh : 2*(K*b)+100*b ≤ H) (hn : p+2*H = n) (hp : 20*b < p)
    (hc : Visible p c) (co : Core D p b c) :
    ∃ col, On D n r (40*r) (fun x => ¬Periodic n (2*H+6*b) b x) col := by
  obtain ⟨col, t, bound, f⟩ := greedy hr hb hh hn hp hc co
  refine ⟨col, ?_⟩
  intro x y vx hx chain
  have key : Valid D n y ∧ ¬ Periodic n (2*H+6*b) b y ∧
      ∀ i, i < n-10*r → x (i+(t x+r)) = y (i+(t y+r)) := by
    induction chain with
    | refl => exact ⟨vx,hx,fun _ _ => rfl⟩
    | @tail y z _ step ih =>
      obtain ⟨⟨l,d,hl,p⟩,eq,hz⟩ := step
      have g := f _ _ _ _ p hl eq ih.2.1 hz
      have := bound y
      exact ⟨p.valid.2,hz,fun i hi => (ih.2.2 i hi).trans
        (p.overlap (by omega) (by omega) (by omega))⟩
  have a := bound x
  have u := bound y
  exact (common hs vx key.1 (m := n-10*r) (by omega) (by omega) (by omega) key.2.2).increase
    (by omega)

theorem sharpen {H K p : ℕ} {c : Word A → Fin K}
    (hs : Serial D) (hr : 1 ≤ r) (hb : b = 4*r) (hh : 2*(K*b)+100*b ≤ H)
    (hn : p+2*H=n) (hp : 20*b < p) (hl : 4*H+1000*r+b*b < n)
    (hc : Visible p c) (co : Core D p b c) :
    Colors D n r (3274*r) 2 := by
  obtain ⟨c', h⟩ := color_other hs hr hb hh hn hp hc co
  obtain ⟨e, g⟩ := color_periodic (n := n) (s := 40*r+2*r) (M := 2*H+6*b) (b := b) hs
    (by omega) (by omega) (by omega)
  exact (combine h g).diameter (by omega)

/-- Two colors give linear control on the tail for each positive scale. -/
theorem linear_tail {X : ℕ → Base} (g : Growing X) (h : AtEachScale X)
    (r : ℕ) (hr : 1 ≤ r) :
    ∃ I, ∀ i, I ≤ i → Colors (X i).D (X i).n r (3274*r) 2 := by
  let b := 4*r
  let K := ((tower 4)^2)^(b*b)
  let H := 2*(K*b)+100*b
  have hb : 1 ≤ b := by dsimp [b]; omega
  obtain ⟨I, hI⟩ := all_gaps (sublinear_of_palettes g h) b (2*b) (by omega)
  obtain ⟨J, hJ⟩ := g (4*H+40*b+2+1000*r+b*b)
  refine ⟨max I J, fun i hi => ?_⟩
  let n := (X i).n
  let p := n-2*H
  have hn : 4*H+40*b+2+1000*r+b*b ≤ n := hJ i (by omega)
  have hp : p+2*H = n := by dsimp [p]; omega
  have gap (j : ℕ) (lo : 1 ≤ j) (up : j ≤ b) :
      Proper (X i).D j (tower (4 + (p-1-4*b)/j)) := by
    apply Proper.palette (hI i (by omega) _ lo up)
    apply tower_mono
    apply Nat.le_add_left_of_le
    apply (Nat.le_div_iff_mul_le lo).mpr
    have eq : n / (2*b) * (2*b) ≤ n := Nat.div_mul_le_self _ _
    have e := Nat.mul_le_mul_left (n/(2*b)) up
    rw [Nat.mul_left_comm] at eq
    change n / (2*b) * j ≤ p-1-4*b
    omega
  obtain ⟨c, vis, co⟩ := core_exists hb (show 4 ≤ 4 by omega) (by omega) gap
  exact sharpen (X i).serial hr rfl le_rfl hp (by omega)
    (by change 4*H+1000*r+b*b < n; omega) vis co

end ShiftGraphs
