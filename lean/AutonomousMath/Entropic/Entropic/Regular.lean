import Entropic.Kernel

namespace Entropic
open Finset Classical
noncomputable section
variable {X : Type} [Fintype X]

structure Regular (X : Type) [Fintype X] where
  adj : X → X → Bool
  sym : ∀ x y, adj x y = adj y x
  irref : ∀ x, adj x x = false
  d : ℕ
  large : 3 ≤ d
  degree : ∀ x, (univ.filter fun y => adj x y).card = d

namespace Regular
variable (G : Regular X)

def N (x : X) := univ.filter fun y => G.adj x y
def q := (G.d : ℝ) - 1

theorem card (x : X) : (G.N x).card = G.d := G.degree x
theorem flip {x y : X} : x ∈ G.N y ↔ y ∈ G.N x := by simp [N,G.sym x y]
theorem big : (3:ℝ) ≤ G.d := by exact_mod_cast G.large
theorem q_two : 2 ≤ G.q := by unfold q; linarith [G.big]
theorem dp : 0 < (G.d : ℝ) := by linarith [G.big]
theorem qp : 0 < G.q := by linarith [G.q_two]

def kernel : Kernel X where
  q x y := if y ∈ G.N x then 1/(G.d:ℝ) else 0
  pos x y := by split <;> positivity
  sym x y := by simp only [G.flip (x := y)]
  rows x := by
    rw [← sum_filter]
    simp [G.card,G.dp.ne']

theorem act (f : X → ℝ) (x : X) :
    (G.d:ℝ)*G.kernel.act f x = ∑ y ∈ G.N x, f y := by
  unfold Kernel.act
  simp only [kernel,ite_mul,zero_mul]
  rw [← sum_filter,mul_sum]
  refine sum_congr (by simp) fun y _ => ?_
  rw [← mul_assoc,mul_div_cancel₀ _ G.dp.ne',one_mul]

variable (α : X → ℝ)

def edge : ℕ → X → X → ℝ
  | 0,x,y => if y ∈ G.N x then α x / G.d else 0
  | i+1,x,y => if y ∈ G.N x then
      (∑ z ∈ (G.N x).erase y, edge i z x) / G.q else 0

def K : ℕ → X → ℝ
  | 0 => α
  | i+1 => fun y => ∑ x ∈ G.N y, G.edge α i x y

theorem first : G.kernel.act α = G.K α 1 := by
  funext x
  apply mul_left_cancel₀ G.dp.ne'
  rw [G.act,K,mul_sum]
  refine sum_congr rfl fun y hy => ?_
  rw [edge,ite_eq_left ((G.flip).mp hy),mul_div_cancel₀ _ G.dp.ne']

theorem update (i : ℕ) {x y : X} (hy : y ∈ G.N x) :
    G.q * G.edge α (i+1) x y = G.K α (i+1) x - G.edge α i y x := by
  rw [edge,ite_eq_left hy,mul_div_cancel₀ _ G.qp.ne',K]
  exact eq_sub_of_add_eq (sum_erase_add _ _ hy)

theorem outgoing (i : ℕ) (x : X) :
    ∑ y ∈ G.N x, G.edge α i x y = G.K α i x := by
  cases i with
  | zero =>
    rw [K]
    calc
      _ = ∑ _y ∈ G.N x, α x / G.d := sum_congr rfl fun y hy => by rw [edge,ite_eq_left hy]
      _ = _ := by rw [sum_const,nsmul_eq_mul,G.card,mul_div_cancel₀ _ G.dp.ne']
  | succ i =>
    apply mul_left_cancel₀ G.qp.ne'
    rw [mul_sum]
    calc
      _ = ∑ y ∈ G.N x, (G.K α (i+1) x - G.edge α i y x) :=
        sum_congr rfl fun y hy => G.update α i hy
      _ = _ := by rw [sum_sub_distrib,sum_const,nsmul_eq_mul,G.card,K,q]; ring

theorem step (i : ℕ) (x : X) :
    (G.q+1)*G.kernel.act (G.K α (i+1)) x = G.K α i x + G.q*G.K α (i+2) x := by
  rw [show G.q+1 = G.d by unfold q; ring,G.act,← G.outgoing α i x]
  change _ = _ + G.q*(∑ y ∈ G.N x, G.edge α (i+1) y x)
  rw [mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun y hy => by rw [G.update α i (G.flip.mp hy)]; ring

theorem edge_pos (ha : Law α) (i : ℕ) (x y : X) : 0 ≤ G.edge α i x y := by
  induction i generalizing x y with
  | zero =>
    rw [edge]
    split
    · exact div_nonneg (ha.pos _) G.dp.le
    exact le_rfl
  | succ i ih =>
    rw [edge]
    split
    · exact div_nonneg (sum_nonneg fun z _ => ih z x) G.qp.le
    exact le_rfl

theorem law (ha : Law α) (i : ℕ) : Law (G.K α i) := by
  induction i with
  | zero => exact ha
  | succ i ih =>
    constructor
    · intro x
      exact sum_nonneg fun y _ => G.edge_pos α ha i y x
    calc
      _ = ∑ x, ∑ y, if y ∈ G.N x then G.edge α i y x else 0 := by simp [mass,K]
      _ = ∑ y, ∑ x, if y ∈ G.N x then G.edge α i y x else 0 := sum_comm
      _ = mass (G.K α i) := by
        refine sum_congr rfl fun y _ => ?_
        simp_rw [G.flip (x := y)]
        rw [← sum_filter]
        simpa using G.outgoing α i y
      _ = 1 := ih.total

end Regular
end
end Entropic
