import RankFour.MagicClique

/-! Explicit joint eigenvectors in the order 00,01,10,11.
The row and column conventions are those of MagicSquare. -/

namespace RankFour.Magic

private def phase (b : Bool) : ℤ := if b then -1 else 1

def weight (a : Vertex) (k : Outcome) : ℤ :=
  let i := a.2.1
  let j := a.2.2
  let r := k.1
  let s := k.2
  if a.1.1 then
    if a.1.2 = 0 then
      if r = i then phase (j && s) else 0
    else if a.1.2 = 1 then
      if s = i then phase (j && r) else 0
    else if (r ^^ s) = i then phase (j && r) else 0
  else if a.1.2 = 0 then
    if k = a.2 then 1 else 0
  else phase ((i && s) ^^ (j && r) ^^ (decide (a.1.2 = 2) && r && s))

def norm (a : Vertex) : ℤ :=
  if a.1.1 then 2 else if a.1.2 = 0 then 1 else 4

def dot (a b : Vertex) : ℤ :=
  weight a (false,false) * weight b (false,false) +
  weight a (false,true) * weight b (false,true) +
  weight a (true,false) * weight b (true,false) +
  weight a (true,true) * weight b (true,true)

theorem norm_dot : ∀ a : Vertex, dot a a = norm a := by decide

theorem zero_dot : ∀ a b : Vertex, b ∈ neighbors a → dot a b = 0 := by
  unfold neighbors
  simp only [Set.mem_ofPred_eq]
  decide


variable {K E V : Type} [Field K] [AddCommGroup E] [Module K E]
  [AddCommGroup V] [Module K V]

def combine (X : Outcome → E →ₗ[K] V) (a : Vertex) : E →ₗ[K] V :=
  (weight a (false,false) : K) • X (false,false) +
  (weight a (false,true) : K) • X (false,true) +
  (weight a (true,false) : K) • X (true,false) +
  (weight a (true,true) : K) • X (true,true)

theorem combine_eq (X : Outcome → E →ₗ[K] V) (i : Outcome) :
    combine X ((false,0),i) = X i := by
  rcases i with ⟨_|_, _|_⟩ <;> simp [combine, weight]

theorem combine_output (X : Outcome → E →ₗ[K] V) :
    combine X (output false) = X (false,false) + X (true,false) ∧
    combine X (output true) = X (false,false) - X (true,false) := by
  simp [combine, output, weight, phase, sub_eq_add_neg]

theorem combine_comp (X : Outcome → E →ₗ[K] V) (Y : Outcome → V →ₗ[K] E)
    (axis : ∀ i j, (Y i).comp (X j) = if i = j then LinearMap.id else 0)
    (a b : Vertex) :
    (combine Y a).comp (combine X b) = (dot a b : K) • LinearMap.id := by
  have read (i : Outcome) :
      (Y i).comp (combine X b) = (weight b i : K) • LinearMap.id := by
    rcases i with ⟨_|_, _|_⟩ <;> simp [combine, LinearMap.comp_add, LinearMap.comp_smul, axis]
  conv => lhs; lhs; unfold combine
  simp only [LinearMap.add_comp, LinearMap.smul_comp, read, dot, Int.cast_add, Int.cast_mul,
    add_smul, mul_smul]

theorem norm_ne (two : (2 : K) ≠ 0) (a : Vertex) : (norm a : K) ≠ 0 := by
  unfold norm
  have four : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 from by norm_num]
    exact mul_ne_zero two two
  split_ifs <;> simp [two, four]

end RankFour.Magic
