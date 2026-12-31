import Light.TwinPattern

namespace Light.Twin
open Set
noncomputable section

abbrev Plan := ℕ → Pattern
abbrev V := ℕ → ℝ
def src : V := fun _ => 0
def dst : V := fun i => if i = 0 then 1 else 0

variable (p : Plan)

def d : ℕ → ℝ
  | 0 => 1
  | j+1 => d j / (2*(p j).n)

theorem dp (j : ℕ) : 0 < d p j := by
  induction j with
  | zero => norm_num [d]
  | succ j ih =>
    have := (p j).pos
    rw [d]
    positivity

theorem ratio (j : ℕ) : 2 * (p j).n * d p (j+1) = d p j := by
  have := (p j).pos
  rw [d, mul_div_cancel₀ _ (by positivity)]

theorem shrink (j : ℕ) : 2 * d p (j+1) ≤ d p j := by
  have h : (1:ℝ) ≤ (p j).n := by exact_mod_cast (p j).pos
  nlinarith [ratio p j, dp p (j+1)]

theorem decay : Filter.Tendsto (d p) Filter.atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
      (by norm_num)) (fun j => (dp p j).le) ?_
  intro j
  induction j with
  | zero => simp [d]
  | succ j ih => dsimp at ih ⊢; rw [pow_succ]; linarith [shrink p j]

/-- Old coordinates interpolate with height. A fresh coordinate records
the horizontal position in each copy of the dyadic fan. -/
def place (j : ℕ) (x y : V) (h : ℕ) (b : ℝ) : V := fun k =>
  if k = j+1 then b * d p (j+1)
  else x k + (h:ℝ) * ((y k - x k) / (2 * (p j).n))

def mirror (a : Pattern) (i k : ℕ) :=
  a.z i (min k (2*a.n-k))

def branch (j : ℕ) (x y : V) (i k : ℕ) :=
  place p j x y k (mirror (p j) i k)
def cross (j : ℕ) (x y : V) (k : ℕ) :=
  place p j x y (p j).n ((k:ℝ) - (p j).w)

def pieces (n : ℕ) (f : ℕ → V) : Set (V × V) :=
  (fun k => (f k,f (k+1))) '' Iio n

def fan (j : ℕ) (x y : V) : Set (V × V) :=
  (⋃ i ∈ Iic (p j).w, pieces (2*(p j).n) (branch p j x y i)) ∪
    pieces (2*(p j).w) (cross p j x y)

def edges : ℕ → Set (V × V)
  | 0 => {(src,dst)}
  | j+1 => ⋃ e ∈ edges j, fan p j e.1 e.2

def E (j : ℕ) (x y : V) := (x,y) ∈ edges p j

theorem edge_finite (j : ℕ) : (edges p j).Finite := by
  have part (n : ℕ) (f : ℕ → V) : (pieces n f).Finite :=
    (finite_Iio n).image _
  induction j with
  | zero => exact finite_singleton _
  | succ j ih =>
    rw [edges]
    exact ih.biUnion fun e _ =>
      ((finite_Iic _).biUnion (fun i _ => part _ _)).union (part _ _)

variable {p} {x y : V} {j : ℕ}

theorem E.branch_step (e : E p j x y) {i : ℕ} (hi : i ≤ (p j).w)
    {k : ℕ} (hk : k < 2*(p j).n) :
    E p (j+1) (branch p j x y i k) (branch p j x y i (k+1)) := by
  unfold E
  rw [edges]
  exact mem_iUnion₂.mpr ⟨(x,y),e,Or.inl (mem_iUnion₂.mpr ⟨i,hi,k,hk,rfl⟩)⟩

theorem E.cross_step (e : E p j x y) {k : ℕ} (hk : k < 2*(p j).w) :
    E p (j+1) (cross p j x y k) (cross p j x y (k+1)) := by
  unfold E
  rw [edges]
  exact mem_iUnion₂.mpr ⟨(x,y),e,Or.inr ⟨k,hk,rfl⟩⟩

theorem children {u v : V} (e : E p (j+1) u v) :
    ∃ x y, E p j x y ∧ ((∃ i ≤ (p j).w, ∃ k < 2*(p j).n,
    (branch p j x y i k,branch p j x y i (k+1)) = (u,v)) ∨
    (∃ k < 2*(p j).w, (cross p j x y k,cross p j x y (k+1)) = (u,v))) := by
  unfold E at e
  rw [edges] at e
  obtain ⟨⟨x,y⟩,he,h⟩ := mem_iUnion₂.mp e
  refine ⟨x,y,he,?_⟩
  rcases h with h|h
  · obtain ⟨i,hi,k,hk,hke⟩ := mem_iUnion₂.mp h
    exact Or.inl ⟨i,hi,k,hk,hke⟩
  obtain ⟨k,hk,hke⟩ := h
  exact Or.inr ⟨k,hk,hke⟩

theorem mid (x y : V) {i : ℕ} (hi : i ≤ (p j).w) :
    branch p j x y i (p j).n = cross p j x y (2*i) := by
  simp only [branch,mirror,show 2*(p j).n-(p j).n = (p j).n by omega,
    min_self, (p j).stop i hi,cross,Nat.cast_mul,Nat.cast_ofNat]

end
end Light.Twin
