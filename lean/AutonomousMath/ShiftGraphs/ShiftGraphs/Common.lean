import ShiftGraphs.Paths

/-! # Short paths between windows with a common substring -/
namespace ShiftGraphs
variable {A : Type} {D : A → A → Prop} {n r l m : ℕ} {x y z : Word A}

def drop (x : Word A) (k : ℕ) : Word A := fun i => x (i+k)

theorem Valid.drop (v : Valid D n x) {a : ℕ} (h : a+m ≤ n) :
    Valid D m (ShiftGraphs.drop x a) := by
  intro i hi
  unfold ShiftGraphs.drop
  rw [show i+1+a=i+a+1 by omega]
  exact v _ (by omega)

theorem Near.increase (h : Near D n l x y) (hl : l ≤ m) : Near D n m x y := by
  obtain ⟨k, d, hk, p⟩ := h
  exact ⟨_, _, hk.trans hl, p⟩

theorem common_start (hs : Serial D) (v : Valid D n x) (w : Valid D n y)
    (hm : 0 < m) (he : ∀ i, i < m → x i = y i) (hl : n ≤ m+l) :
    Near D n (2*l) x y := by
  induction l generalizing x y m with
  | zero =>
    exact ⟨0, 0, Nat.zero_le _, .stay v fun i hi => he i (by omega)⟩
  | succ l ih =>
    obtain ⟨a, ha⟩ := (hs (x 0)).1
    let add (t : Word A) : Word A := fun i => if i = 0 then a else t (i-1)
    have shift (t : Word A) : Slide n (add t) t := by
      intro i _
      simp [add]
    have ok (t : Word A) (u : Valid D n t) (h : t 0 = x 0) : Valid D n (add t) := by
      intro i hi
      cases i with
      | zero => simpa [add, h] using ha
      | succ i => simpa [add] using u i (by omega)
    have vx := ok x v rfl
    have vy := ok y w (he _ hm).symm
    have ht := ih vx vy (m := m+1) (by omega) (by
      rintro (_|i) hi
      · rfl
      · simpa [add] using he i (by omega)) (by omega)
    have px : Near D n 1 x (add x) := ⟨_, _, le_rfl, (Path.refl v).left vx (shift x)⟩
    have py : Near D n 1 y (add y) := ⟨_, _, le_rfl, (Path.refl w).left vy (shift y)⟩
    exact ((px.trans ht).trans py.symm).increase (by omega)

theorem slide_to (hs : Serial D) (v : Valid D n x) (hl : l < n) :
    ∃ z, Near D n l x z ∧ Valid D n z ∧ ∀ i, i+l < n → z i = x (i+l) := by
  induction l with
  | zero => exact ⟨x, .refl v, v, fun i _ => rfl⟩
  | succ l ih =>
    obtain ⟨y, hp, hy, h⟩ := ih (by omega)
    obtain ⟨a, ha⟩ := (hs (y (n-1))).2
    let t : Word A := fun i => if i+1 < n then y (i+1) else a
    have st : Slide n y t := fun i hi => ite_eq_left hi
    have vt : Valid D n t := by
      intro i hi
      rw [st i hi]
      by_cases hh : i+1+1 < n
      · rw [st _ hh]
        exact hy _ hh
      · rw [show t (i+1) = a from ite_eq_right hh, show i+1=n-1 by omega]
        exact ha
    have py : Near D n 1 y t := ⟨_,_,le_rfl, (Path.refl hy).right vt st⟩
    refine ⟨t, hp.trans py, vt, fun i hi => ?_⟩
    rw [st i (by omega), h _ (by omega), show i+1+l=i+(l+1) by omega]

theorem common (hs : Serial D) (v : Valid D n x) (w : Valid D n y)
    {a b : ℕ} (hm : 0 < m) (ha : a+m ≤ n) (hb : b+m ≤ n)
    (he : ∀ i, i < m → x (i+a) = y (i+b)) :
    Near D n (a+2*(n-m)+b) x y := by
  obtain ⟨x', p, v', e⟩ := slide_to hs v (show a < n by omega)
  obtain ⟨y', q, w', f⟩ := slide_to hs w (show b < n by omega)
  have h := common_start hs v' w' hm (fun i hi => by
    rw [e _ (by omega), f _ (by omega), he _ hi]) (show n ≤ m + (n-m) by omega)
  exact (p.trans h).trans q.symm

end ShiftGraphs
