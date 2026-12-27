import Dynamics
namespace Cooling65

def delta (x y : Nat) := (x-y)+(y-x)
theorem flip (x y : Nat) : delta x y=delta y x := by unfold delta; omega

-- Twice the time coordinate of the common cut is u.
def floorAt (u t : Nat) := max ((2*t+2-u)/2) ((u+2-2*t)/2)

theorem floor_iff (u t z : Nat) :
    floorAt u t ≤ z ↔ 2*t+1 ≤ u+2*z ∧ u+1 ≤ 2*t+2*z := by
  unfold floorAt; omega

theorem lipschitz (u i j : Nat) : floorAt u i ≤ floorAt u j + delta i j := by
  have := (floor_iff u j (floorAt u j)).mp (Nat.le_refl _)
  rw [floor_iff]
  unfold delta; omega

variable (u : Nat) (t : Nat → Nat) (I : List Nat) (L : Nat)

def Layout (d : Nat → Nat) :=
  (∀ i ∈ I, floorAt u (t i) ≤ d i ∧ d i ≤ L) ∧
  ∀ i ∈ I, ∀ j ∈ I, i ≠ j → delta (t i) (t j) < delta (d i) (d j)

def Cost (lo hi : Nat) :=
  delta lo hi + (I.length-1) + min (floorAt u lo) (floorAt u hi)

def Extremes (a b : Nat) :=
  a ∈ I ∧ b ∈ I ∧ ∀ i ∈ I, delta (t a) (t i) + delta (t i) (t b) = delta (t a) (t b)

theorem injectLen (f : Nat → Nat) (M : Nat) (nd : I.Nodup)
    (bound : ∀ i ∈ I, f i < M) (inj : ∀ i ∈ I, ∀ j ∈ I, f i=f j → i=j) :
    I.length ≤ M := by
  have distinct : (I.map f).Nodup := by
    induction I with
    | nil => simp
    | cons a I ih =>
      obtain ⟨na,n⟩ := List.nodup_cons.mp nd
      simp only [List.map_cons,List.nodup_cons]
      refine ⟨?_,ih n (fun i h => bound i (by simp [h]))
        (fun i hi j hj => inj i (by simp [hi]) j (by simp [hj]))⟩
      intro h
      obtain ⟨i,hi,e⟩ := List.mem_map.mp h
      exact na ((inj i (by simp [hi]) a (by simp) e) ▸ hi)
  have sub : I.map f ⊆ List.range M := by
    intro x h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    exact List.mem_range.mpr (bound i hi)
  simpa using distinct.length_le_of_subset sub

-- Place the earlier extreme in depth order at a, the other at b.
-- On the three depth intervals the adjusted depth adds the distance
-- to t a, subtracts it, then subtracts the fixed span.
def adj (d : Nat → Nat) (a b i : Nat) :=
  if d i≤d a then d i + delta (t a) (t i)
  else if d i≤d b then d i - delta (t a) (t i)
  else d i - delta (t a) (t b)

theorem ordered {a b : Nat} (e : Extremes t I a b) {d : Nat → Nat}
    (h : Layout u t I L d) (ab : d a ≤ d b) (nd : I.Nodup) :
    Cost u I (t a) (t b) ≤ L := by
  obtain ⟨ha,hb,ext⟩ := e
  have da := h.1 a ha
  have db := h.1 b hb
  have sep (i : Nat) (hi : i ∈ I) (j : Nat) (hj : j ∈ I) (ij : d i < d j) :
      d i + delta (t i) (t j) < d j := by
    have ne : i ≠ j := by intro eq; subst j; omega
    have := h.2 i hi j hj ne
    unfold delta at *; omega
  have gap : d a + delta (t a) (t b) ≤ d b := by
    by_cases eq : a=b
    · subst b; simp [delta]
    have := h.2 a ha b hb eq
    unfold delta at *; omega
  have val (i : Nat) (hi : i ∈ I) :
      floorAt u (t a) ≤ adj t d a b i ∧ adj t d a b i + delta (t a) (t b) ≤ L := by
    have di := h.1 i hi
    have mid := ext i hi
    unfold adj
    split
    · next le =>
      have : d i + delta (t a) (t i) ≤ d a := by
        by_cases eq : a=i
        · subst i; simp [delta]
        have := h.2 a ha i hi eq
        unfold delta at *; omega
      have := lipschitz u (t a) (t i)
      omega
    · next gt =>
      have := sep a ha i hi (by omega)
      split
      · next le =>
        by_cases eq : i=b
        · subst i; omega
        have := h.2 i hi b hb eq
        unfold delta at *; omega
      omega
  have asc (i : Nat) (hi : i ∈ I) (j : Nat) (hj : j ∈ I) (ij : d i < d j) :
      adj t d a b i < adj t d a b j := by
    have s := sep i hi j hj ij
    have pi := ext i hi
    have pj := ext j hj
    have ai : d i ≤ d a → d i + delta (t a) (t i) ≤ d a := by
      intro e
      by_cases eq : i=a
      · subst i; simp [delta]
      have := h.2 a ha i hi (Ne.symm eq)
      unfold delta at *; omega
    have aj : d a < d j → d a + delta (t a) (t j) < d j := sep a ha j hj
    have bi : d i ≤ d b → d i + delta (t i) (t b) ≤ d b := by
      intro e
      by_cases eq : i=b
      · subst i; simp [delta]
      have := h.2 i hi b hb eq
      unfold delta at *; omega
    have f : delta (t a) (t i) ≤ delta (t a) (t j) + delta (t i) (t j) := by
      unfold delta; omega
    have g : delta (t a) (t j) ≤ delta (t a) (t i) + delta (t i) (t j) := by
      unfold delta; omega
    unfold adj
    split
    · next early =>
      have := ai early
      split
      · omega
      · next later =>
        have := aj (by omega)
        split <;> omega
    · next late =>
      have := aj (by omega)
      rw [ite_eq_right (show ¬ d j ≤ d a by omega)]
      split
      · next early =>
        have := bi early
        split <;> omega
      · next out =>
        rw [ite_eq_right (show ¬ d j ≤ d b by omega)]; omega
  have card : I.length ≤ L + 1 - delta (t a) (t b) - floorAt u (t a) := by
    apply injectLen I (fun i => adj t d a b i - floorAt u (t a)) _ nd
    · intro i hi; have := val i hi; omega
    intro i hi j hj eq
    have := val i hi
    have := val j hj
    by_cases ij : d i < d j
    · have := asc i hi j hj ij; omega
    by_cases ji : d j < d i
    · have := asc j hj i hi ji; omega
    by_cases ne : i≠j
    · have := h.2 i hi j hj ne; unfold delta at *; omega
    exact Classical.byContradiction ne
  unfold Cost
  omega


def rank (I : List Nat) (i : Nat) := I.countP (fun j => decide (j<i))

theorem rank_lt {i : Nat} (h : i ∈ I) : rank I i < I.length := by
  have lim : rank I i ≤ I.length := List.countP_le_length
  have ne : rank I i ≠ I.length := by
    intro e
    have := List.countP_eq_length.mp e i h
    simp at this
  omega

theorem rank_inc {i j : Nat} (h : i ∈ I) (lt : i<j) : rank I i < rank I j := by
  induction I with
  | nil => contradiction
  | cons x xs ih =>
    have le : rank xs i ≤ rank xs j := by
      apply List.countP_mono_left
      intro y _ l
      simp at l ⊢; omega
    simp only [List.mem_cons] at h
    rcases h with rfl | mem
    · simp [rank,lt] at le ⊢
      omega
    have := ih mem
    unfold rank at *
    rw [List.countP_cons,List.countP_cons]
    by_cases low : x<i
    · simp [low,show x<j by omega]; omega
    simp [low]; omega

def Depth (a b i : Nat) :=
  if floorAt u (t a) ≤ floorAt u (t b) then
    floorAt u (t a) + (t i - t a) + rank I i
  else
    floorAt u (t b) + (t b - t i) + (I.length-1-rank I i)

theorem realization {a b : Nat}
    (ab : ∀ i ∈ I, t a ≤ t i ∧ t i ≤ t b)
    (mono : ∀ i j, i<j → t i ≤ t j)
    (fit : Cost u I (t a) (t b) ≤ L) : Layout u t I L (Depth u t I a b) := by
  constructor
  · intro i hi
    have := rank_lt I hi
    have := ab i hi
    have := lipschitz u (t i) (t a)
    have := lipschitz u (t i) (t b)
    unfold Cost at fit
    unfold Depth
    unfold delta at *
    split <;> omega
  intro i hi j hj ne
  have := ab i hi
  have := ab j hj
  have := rank_lt I hi
  have := rank_lt I hj
  have inc (x : Nat) (hx : x ∈ I) (y : Nat) (lt : x<y) :
      t x ≤ t y ∧ rank I x < rank I y := ⟨mono x y lt, rank_inc I hx lt⟩
  by_cases ij : i<j
  · have := inc i hi j ij
    unfold Depth delta; split <;> omega
  have := inc j hj i (by omega)
  unfold Depth delta; split <;> omega

def Required : Nat :=
  if h : I=[] then 0 else Cost u I (t (I.min h)) (t (I.max h))

theorem feasible (mono : ∀ i j, i<j → t i ≤ t j) (nd : I.Nodup) :
    (∃ d, Layout u t I L d) ↔ Required u t I ≤ L := by
  unfold Required
  split
  · next e =>
    subst I
    simp [Layout]
  · next nz =>
    let a := I.min nz
    let b := I.max nz
    have ab (i : Nat) (hi : i ∈ I) : t a ≤ t i ∧ t i ≤ t b := by
      have lo : a≤i := List.min_le_of_mem hi
      have up : i≤b := List.le_max_of_mem hi
      constructor
      · by_cases e : a=i
        · rw [e]; omega
        exact mono a i (by omega)
      by_cases e : i=b
      · rw [e]; omega
      exact mono i b (by omega)
    constructor
    · rintro ⟨d,h⟩
      by_cases ord : d a ≤ d b
      · apply ordered u t I L (a:=a) (b:=b) _ h ord nd
        exact ⟨List.min_mem nz,List.max_mem nz,by intro i hi; have := ab i hi; unfold delta; omega⟩
      have ext : Extremes t I b a :=
        ⟨List.max_mem nz,List.min_mem nz,by intro i hi; have := ab i hi; unfold delta; omega⟩
      have z := ordered u t I L ext h (by omega) nd
      change Cost u I (t a) (t b) ≤ L
      unfold Cost delta at *
      omega
    intro z
    exact ⟨_, realization u t I L ab mono z⟩

#print axioms feasible
end Cooling65

