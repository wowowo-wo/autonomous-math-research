import SumRank.Tournament

/-! # Sharper rank bounds by counting only a corner of the triangle -/

namespace SumRank
open Finset
open scoped Classical
noncomputable section

namespace Tournament

/-- Retain the first m+s rows and last m+s columns of the strict upper
triangle of order 2m+s+1. The first coordinate indexes the columns. -/
abbrev Corner (m s : ℕ) := Σ j : Fin (m+s), Fin (min (m+1+j.val) (m+s))

theorem enough (m s : ℕ) (hs : 2*m*m ≤ s*(s+1)) :
    m*((m+s)+(m+s)) ≤ Fintype.card (Corner m s) := by
  unfold Corner
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => min (m+1+i) (m+s))]
  have left : (∑ i ∈ range s, min (m+1+i) (m+s)) = s*(m+1) + ∑ i ∈ range s, i := by
    have eq : (∑ i ∈ range s, min (m+1+i) (m+s)) = ∑ i ∈ range s, (m+1+i) := by
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      exact min_eq_left (by omega)
    rw [eq,sum_add_distrib,sum_const,card_range,smul_eq_mul]
  have right : (∑ i ∈ range m, min (m+1+(s+i)) (m+s)) = m*(m+s) := by
    have e (i) : min (m+1+(s+i)) (m+s) = m+s := min_eq_right (by omega)
    simp only [e]
    rw [sum_const,card_range,smul_eq_mul]
  rw [show range (m+s) = range (s+m) by rw [Nat.add_comm m s],sum_range_add,left,right]
  have prior : s*(s-1)+s = s*s := by
    cases s with
    | zero => simp
    | succ s => rw [Nat.succ_sub_one]; ring
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 2)
  rw [add_mul,add_mul,sum_range_id_mul_two]
  nlinarith only [prior,hs]

variable {m s : ℕ}

def cornerRow (p : Corner m s) : Fin (m+s) :=
  ⟨p.2.val,p.2.isLt.trans_le (min_le_right _ _)⟩

private theorem corner_eq {p q : Corner m s}
    (r : cornerRow p = cornerRow q) (c : p.1 = q.1) : p = q := by
  obtain ⟨i,x⟩ := p
  obtain ⟨j,y⟩ := q
  change i = j at c
  subst j
  have eq : x = y := Fin.ext (congrArg (fun z : Fin (m+s) => z.val) r)
  rw [eq]

def first (m s : ℕ) (i : Fin (m+s)) : Fin (2*m+s+1) := ⟨i.val,by omega⟩
def last (m s : ℕ) (j : Fin (m+s)) : Fin (2*m+s+1) := ⟨m+1+j.val,by omega⟩

private theorem first_inj (m s : ℕ) : Function.Injective (first m s) := by
  intro i j eq
  exact Fin.ext (congrArg (fun z : Fin (2*m+s+1) => z.val) eq)

private theorem last_inj (m s : ℕ) : Function.Injective (last m s) := by
  intro i j eq
  have val : m+1+i.val = m+1+j.val := congrArg Fin.val eq
  exact Fin.ext (Nat.add_left_cancel val)

/-- It suffices to prescribe as many independent bits as the two
lists require. Ignore any remaining positions of the corner. -/
theorem avoid_corner (m s : ℕ) (hm : 1 ≤ m) (hs : 2*m*m ≤ s*(s+1)) :
    ∃ g : Board (2^m), ∀ a b : Fin (2*m+s+1) → Fin (2^m),
      Function.Injective a → Function.Injective b →
      ¬ ∀ i j, i < j → arrow g (a i) (b j) := by
  have pos : 1 ≤ s := by
    by_contra! z
    have eq : s = 0 := by omega
    rw [eq] at hs
    nlinarith
  let J := Fin (m*((m+s)+(m+s)))
  have size : Fintype.card J ≤ Fintype.card (Corner m s) := by
    rw [Fintype.card_fin]
    exact enough m s hs
  obtain ⟨sel⟩ := Function.Embedding.nonempty_of_card_le size
  let W := Lists (2^m) (m+s)
  have cost : Fintype.card W = 2^Fintype.card J := by
    simp only [W,J,Lists,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,← pow_add,
      ← pow_mul]
    rw [← Nat.mul_add]
  have missing : ∃ w : W, ¬ rowsOK w := by
    let x : Fin (2^m) := ⟨0,Nat.two_pow_pos _⟩
    let i : Fin (m+s) := ⟨0,by omega⟩
    let j : Fin (m+s) := ⟨1,by omega⟩
    refine ⟨(fun _ => x,fun _ => x),fun ok => ?_⟩
    have e : i = j := ok.1 rfl
    exact Nat.zero_ne_one (congrArg Fin.val e)
  let K (w : W) (j : J) := address (w.1 (cornerRow (sel j))) (w.2 (sel j).1)
  let D (w : W) (j : J) := direction (w.1 (cornerRow (sel j))) (w.2 (sel j).1)
  have distinctCorner (g : Board (2^m)) (w : W) (ok : rowsOK w)
      (matchBit : ∀ j, g (K w j) = D w j) : Function.Injective (K w) := by
    intro i j e
    have dir := (matchBit i).symm.trans ((congrArg g e).trans (matchBit j))
    obtain ⟨r,c⟩ := ordered e dir
    exact sel.injective (corner_eq (ok.1 r) (ok.2 c))
  obtain ⟨g,h⟩ := avoid_pattern rowsOK missing K D cost distinctCorner
  refine ⟨g,fun a b ha hb tri => h (a ∘ first m s,b ∘ last m s)
    ⟨ha.comp (first_inj m s),hb.comp (last_inj m s)⟩ ?_⟩
  intro j
  have lt : first m s (cornerRow (sel j)) < last m s (sel j).1 :=
    (sel j).2.isLt.trans_le (min_le_left _ _)
  exact (tri _ _ lt).2

end Tournament

/-- The corner count gives the rank bound 2m+s for every integer s
with s(s+1) at least twice the square of m. -/
theorem tournament_corner (m s : ℕ) (hm : 1 ≤ m) (hs : 2*m*m ≤ s*(s+1)) :
    ∃ A : Fin (2^m) → Fin (2^m) → ℝ,
      (∀ i j, A i j = 0 ∨ A i j = -1) ∧
      (∀ i, A i i = 0) ∧
      (∀ i j, i ≠ j → A i j + A j i = -1) ∧
      (∀ r, 2*m+s < r → ¬ Minor A r 0) ∧
      Gap (fun i j => A i j + A j i) 0 := by
  obtain ⟨g,h⟩ := Tournament.avoid_corner m s hm hs
  exact ⟨Tournament.matrix g,Tournament.values g,Tournament.diag g,
    fun _ _ ne => Tournament.pair g ne,fun _ hr => Tournament.small h hr,Tournament.full g⟩

end
end SumRank
