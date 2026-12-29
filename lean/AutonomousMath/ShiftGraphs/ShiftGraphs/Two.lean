import ShiftGraphs.Weak

/-! # A two-color reduction for long windows -/
namespace ShiftGraphs
open Marks
variable {A : Type} {D : A → A → Prop} {K b r p n H : ℕ} {c : Word A → Fin K}

def labels (c : Word A → Fin K) (x : Word A) (i : ℕ) := c (drop x i)

theorem path_labels {l : ℕ} {d : ℤ} {x y : Word A}
    (hn : p+2*H = n) (hl : l ≤ r) (h : Path D n x y l d) (hc : Visible p c) :
    Match H r (labels c x) (labels c y) d := by
  intro i j il iu e
  apply hc
  intro t ht
  exact h.overlap (by omega : l ≤ t+i) (by omega) (k := t+j) (by omega)

theorem marked_core {l i j : ℕ} {d : ℤ} {x y : Word A}
    (hn : p+2*H = n) (hl : l ≤ r) (h : Path D n x y l d)
    (hr : 1 ≤ r) (hh : 2*(K*b)+10*b ≤ H) (hb : 4*r = b)
    (hc : Visible p c) (co : Core D p b c)
    (lf : Last b (H+r) (labels c x) i) (lg : Last b (H+r) (labels c y) j)
    (li : H ≤ i+2*(K*b)) (lj : H ≤ j+2*(K*b))
    (e : i+r < H ↔ j+r < H) :
    ∀ s, s < p-10*b → x (s+(i+5*b)) = y (s+(j+5*b)) := by
  have := h.disp
  have iu := lf.2.1
  have ju := lg.2.1
  obtain ⟨eq, lo, hi⟩ := selected (by omega) (by omega)
    (path_labels hn hl h hc) (path_labels hn hl h.rev hc) hr hh hb lf lg li lj e
  have hd : ∀ u v : ℕ, u < p → (u:ℤ) = v + (j+d-i) → drop x i u = drop y j v := by
    intro u v hu h'
    exact h.overlap (by omega : l ≤ u+i) (by omega) (k := v+j) (by omega)
  intro s hs
  rw [show s+(i+5*b)=s+5*b+i by omega, show s+(j+5*b)=s+5*b+j by omega]
  exact co (drop x i) (drop y j)
    (h.valid.1.drop (by omega)) (h.valid.2.drop (by omega)) eq _ lo hi
    (fun u v _ h' e' => hd u v (by omega) e')
    (fun u v _ h' e' => hd u v (by omega) e')
    (s+5*b) (by omega) (by omega)

theorem two_colors (hs : Serial D) (hr : 1 ≤ r) (hn : p+2*H = n)
    (hp : 10*b < p) (hh : 2*(K*b)+10*b ≤ H) (hb : 4*r = b)
    (hc : Visible p c) (co : Core D p b c) :
    Colors D n r (4*(2*H+10*b)) 2 := by
  choose t ht using fun x : Word A =>
    last_exists (r := r) (b := b) (f := labels c x) H (by omega)
  let col : Word A → Fin 2 := fun x => if t x + r < H then 1 else 0
  have upper (x : Word A) := (ht x).1.2.1
  refine ⟨col, same_string (f := fun x => t x + 5*b) (k := 2*H+10*b)
    hs (by omega) (fun x _ => by have := upper x; omega)
    ?_ (fun x y _ _ => by have := upper x; have := upper y; omega)⟩
  rintro x y ⟨l,d,hl,h⟩ e i hi
  have same : t x+r < H ↔ t y+r < H := by
    simp only [col] at e
    split at e <;> split at e <;> omega
  exact marked_core hn hl h hr hh hb hc co (ht x).1 (ht y).1 (ht x).2 (ht y).2
    same i (by omega)

end ShiftGraphs
