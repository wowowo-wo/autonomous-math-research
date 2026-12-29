import Multicoloring.ArithmeticPowers

/-! A doubling chain and two additional gates realize a threshold monoid.
The number of its irreducible positive widths is exponential in chain length. -/

namespace Multicoloring.Arithmetic

/-- The chain ends at z. The two gates impose z + y = d and y + b = z. -/
def threshold (h : ℕ) : Data (Fin (h+1) ⊕ Fin 3) (Fin h ⊕ Bool) where
  D
    | .inl i => Sum.inl ∘ (chain h).D i
    | .inr false => ![.inl (Fin.last h),.inr 0,.inr 2]
    | .inr true => ![.inr 0,.inr 1,.inl (Fin.last h)]
  o := .inr 2

theorem threshold_order (h : ℕ) :
    Nat.card (Data.Vertex (Fin (h+1) ⊕ Fin 3) (Fin h ⊕ Bool)) = 107 + 43*h := by
  rw [Data.order]
  simp only [Nat.card_sum,Nat.card_fin,
    show Nat.card Bool = 2 by rw [Nat.card_eq_fintype_card]; rfl]
  omega

theorem threshold_exact (h d : ℕ) :
    Feasible (threshold h).D (threshold h).o d 0 ↔ d = 0 ∨ 2^h ≤ d := by
  have hk : 0 < 2^h := by positivity
  constructor
  · rintro ⟨x,hx,ho,e⟩
    let v (i : Fin (h+1)) := x (.inl i)
    have mono : Monotone v := by
      apply Fin.monotone_iff_le_succ.mpr
      intro i
      exact (Nat.le_add_right (v i.castSucc) (v i.castSucc)).trans (e (.inl i)).1
    have dv := (chain_exact h (v (Fin.last h))).mp
      ⟨v,fun i => mono (Fin.le_last i),rfl,fun i => e (.inl i)⟩
    by_cases hz : v (Fin.last h) = 0
    · left
      have a : x (.inr 2) ≤ v (Fin.last h) + x (.inr 0) + 0 := (e (.inr false)).2
      have b : x (.inr 0) + x (.inr 1) ≤ v (Fin.last h) := (e (.inr true)).1
      change x (.inr 2) = d at ho
      omega
    · exact Or.inr ((Nat.le_of_dvd (Nat.pos_of_ne_zero hz) dv).trans (hx _))
  · intro hd
    let z := 2^h * (d / 2^h)
    let y := d % 2^h
    have split : z + y = d := Nat.div_add_mod d (2^h)
    have le : y ≤ z := by
      rcases hd with rfl|hd
      · omega
      · exact (Nat.mod_lt d hk).le.trans
          (Nat.le_of_dvd (Nat.mul_pos hk (Nat.div_pos hd hk)) (dvd_mul_right _ _))
    obtain ⟨v,hv,eq,ev⟩ := (chain_exact h z).mpr (dvd_mul_right _ _)
    change v (Fin.last h) = z at eq
    refine ⟨Sum.elim v ![y,z-y,d],?_,rfl,?_⟩
    · rintro (i|j)
      · exact (hv i).trans (by omega)
      · fin_cases j <;> simp <;> omega
    · rintro (i|(_|_))
      · exact ev i
      · change v (Fin.last h) + y ≤ d ∧ d ≤ v (Fin.last h) + y + 0
        omega
      · change y + (z-y) ≤ v (Fin.last h) ∧ v (Fin.last h) ≤ y + (z-y) + 0
        omega

theorem threshold_round (h d : ℕ) :
    Feasible (threshold h).D (threshold h).o d 1 :=
  ((threshold_exact h (2^h)).mpr (Or.inr le_rfl)).round (by positivity) d

def tailMonoid (k : ℕ) : AddSubmonoid ℕ where
  carrier := {n | n = 0 ∨ k ≤ n}
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro a b ha hb
    change a = 0 ∨ k ≤ a at ha
    change b = 0 ∨ k ≤ b at hb
    change a + b = 0 ∨ k ≤ a+b
    omega

def atoms (M : AddSubmonoid ℕ) : Set ℕ :=
  {n | n ∈ M ∧ 0 < n ∧ ∀ a ∈ M, ∀ b ∈ M, a+b=n → a=0 ∨ b=0}

theorem tail_atoms {k : ℕ} (hk : 0 < k) :
    atoms (tailMonoid k) = Set.Ico k (2*k) := by
  ext n
  change ((n = 0 ∨ k ≤ n) ∧ 0 < n ∧
    ∀ a, (a = 0 ∨ k ≤ a) → ∀ b, (b = 0 ∨ k ≤ b) → a+b=n → a=0 ∨ b=0) ↔
    k ≤ n ∧ n < 2*k
  constructor
  · rintro ⟨hn,pos,h⟩
    by_contra! hbad
    have := h k (Or.inr le_rfl) (n-k) (by omega) (by omega)
    omega
  · intro hn
    exact ⟨by omega, by omega, fun _ _ _ _ _ => by omega⟩

theorem threshold_atom_count (h : ℕ) :
    (atoms (tailMonoid (2^h))).ncard = 2^h := by
  rw [tail_atoms (by positivity), ← Finset.coe_Ico, Set.ncard_coe_finset,Nat.card_Ico]
  omega

end Multicoloring.Arithmetic
