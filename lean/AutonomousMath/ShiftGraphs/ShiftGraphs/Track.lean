import ShiftGraphs.PhaseMove
import ShiftGraphs.Band

/-! # Tracking the margins on a monochromatic chain -/
namespace ShiftGraphs
variable {A : Type} {D : A → A → Prop} {n M b s : ℕ} {x y z : Word A}

structure Track (s : ℕ) (a : Phase n M b x) (u : Phase n M b y) (e : ℤ) : Prop where
  stable : Stable s a.L a.R u.L u.R
  phases : ∀ i : ℤ, u.z i = a.z (i+e)
  left : 5*s < a.L → (a.L:ℤ) = u.L+e
  right : 5*s < a.R → (a.R:ℤ)+e = u.R
  core : (5*s < a.L ∨ 5*s < a.R) → ∀ i k : ℕ, 5*s ≤ i → i+5*s < n →
    (i:ℤ) = k+e → x i = y k

theorem Track.refl (a : Phase n M b x) : Track s a a 0 := by
  exact ⟨⟨rfl, Or.inl rfl⟩, fun i => by simp, fun _ => by simp, fun _ => by simp,
    fun _ _ _ _ _ eq => congrArg x (by omega)⟩

theorem Track.disp {a : Phase n M b x} {u : Phase n M b y} {e : ℤ}
    (t : Track s a u e) (far : 5*s < a.L ∨ 5*s < a.R) :
    -(4*(s:ℤ)) ≤ e ∧ e ≤ 4*s := by
  have h := t.stable.span
  rcases far with g|g
  · have := t.left g
    omega
  · have := t.right g
    omega

theorem Track.step {a : Phase n M b x} {u : Phase n M b y} {e d : ℤ} {l : ℕ}
    (t : Track s a u e) (v : Phase n M b z) (hn : 2*M+4*s+b*b < n)
    (p : Path D n y z l d) (hl : l ≤ s)
    (same : band s ((u.L:ℤ)-u.R) = band s ((v.L:ℤ)-v.R)) :
    Track s a v (e+d) := by
  obtain ⟨f,g,h⟩ := phase_move hn u v p hl
  have := p.disp
  have m := t.stable.span
  refine ⟨t.stable.step (d := d) (by omega) g h same, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [f, t.phases, show i+d+e = i+(e+d) by omega]
  · intro u'
    have := t.left u'
    omega
  · intro v'
    have := t.right v'
    omega
  · intro far i k il ih eq
    have := t.disp far
    let j := ((i:ℤ)-e).toNat
    have hj : (i:ℤ) = j+e := by dsimp [j]; omega
    exact (t.core far i j il ih hj).trans (p.overlap (by omega) (by omega) (by omega))

theorem Track.close {a : Phase n M b x} {u : Phase n M b y} {e : ℤ}
    (t : Track s a u e) (hs : Serial D) (vx : Valid D n x) (vy : Valid D n y)
    (hn : 19*s < n) (hb : b ≤ s) : Near D n (76*s) x y := by
  have := t.stable.span
  by_cases far : 5*s < a.L ∨ 5*s < a.R
  · have he := t.disp far
    let j := (5*(s:ℤ)-e).toNat
    have hj : 5*(s:ℤ) = j+e := by dsimp [j]; omega
    refine (common hs vx vy (m := n-10*s) (a := 5*s) (b := j)
      (by omega) (by omega) (by omega) ?_).increase (by omega)
    intro i hi
    exact t.core far _ _ (by omega) (by omega) (by omega)
  · obtain ⟨k, hk, h⟩ := a.per.offset a.pos e
    have := a.bound
    refine (common hs vx vy (m := n-19*s) (a := 9*s+k) (b := 9*s)
      (by omega) (by omega) (by omega) ?_).increase (by omega)
    intro i hi
    rw [a.aligned _ (by omega) (by omega), u.aligned _ (by omega) (by omega),
        t.phases, h]
    exact congrArg a.z (by omega)

end ShiftGraphs
