import Entropic.Regular
import Mathlib.Data.Fintype.BigOperators

namespace Entropic.Regular
open Real Finset Classical
noncomputable section
variable {X : Type} [Fintype X] (G : Regular X)

def Legal (f : X × X → ℝ) := ∀ x y, y ∉ G.N x → f (x,y) = 0

def move (f : X × X → ℝ) (p : X × X) :=
  if p.2 ∈ G.N p.1 then (∑ z ∈ (G.N p.1).erase p.2, f (z,p.1)) / G.q else 0

def head (f : X × X → ℝ) (y : X) := ∑ x, f (x,y)

theorem head_mass (f : X × X → ℝ) : mass (head f) = mass f := by
  unfold mass head
  rw [Fintype.sum_prod_type,sum_comm]

theorem head_law {f : X × X → ℝ} (h : Law f) : Law (head f) :=
  ⟨fun _ => sum_nonneg fun _ _ => h.pos _,(head_mass f).trans h.total⟩

theorem head_neigh {f : X × X → ℝ} (h : G.Legal f) (y : X) :
    head f y = ∑ x ∈ G.N y, f (x,y) := by
  symm
  exact sum_subset (subset_univ _) fun x _ hn => h x y (mt G.flip.mp hn)

theorem move_legal (f : X × X → ℝ) : G.Legal (G.move f) := by
  intro x y hn
  simp [move,hn]

theorem move_mass {f : X × X → ℝ} (h : G.Legal f) : mass (G.move f) = mass f := by
  rw [← head_mass f]
  unfold mass
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_subset (subset_univ (G.N x)) (fun y _ hn => G.move_legal f x y hn)]
  apply mul_left_cancel₀ G.qp.ne'
  rw [mul_sum]
  calc
    _ = ∑ y ∈ G.N x, (head f x - f (y,x)) := by
      refine sum_congr rfl fun y hy => ?_
      simp only [move,ite_eq_left hy,mul_div_cancel₀ _ G.qp.ne',G.head_neigh h]
      exact eq_sub_of_add_eq (sum_erase_add _ _ hy)
    _ = _ := by
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,G.card,← G.head_neigh h,q]
      ring

theorem move_law {f : X × X → ℝ} (h : G.Legal f) (hl : Law f) : Law (G.move f) := by
  refine ⟨fun p => ?_,(G.move_mass h).trans hl.total⟩
  unfold move
  split
  · exact div_nonneg (sum_nonneg fun _ _ => hl.pos _) G.qp.le
  exact le_rfl

private theorem tangent {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a * log b + a - b ≤ a * log a := by
  rcases ha.eq_or_lt with e|e
  · rw [← e]; simp [hb.le]
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hb e)) e.le
  rw [log_div hb.ne' e.ne',mul_sub a (b/a),mul_div_cancel₀ _ e.ne'] at h
  linarith

theorem move_entropy {f : X × X → ℝ} (h : G.Legal f) (hl : Law f) :
    entropy f ≤ entropy (G.move f) := by
  let F (p : X × X) := f p * log (f p)
  have hf : G.Legal F := fun x y hn => by simp [F,h x y hn]
  unfold entropy ip
  simp only [neg_le_neg_iff,Function.comp_apply]
  change _ ≤ mass F
  rw [← G.move_mass hf]
  refine sum_le_sum ?_
  rintro ⟨x,y⟩ _
  by_cases hy : y ∈ G.N x
  · let b := G.move f (x,y)
    let S := (G.N x).erase y
    have hc : (S.card : ℝ) = G.q := by
      unfold S
      rw [card_erase_of_mem hy,G.card,Nat.cast_sub (by have := G.large; omega),Nat.cast_one,q]
    have tot : ∑ z ∈ S, f (z,x) = G.q*b := by
      simp only [b,S,move,ite_eq_left hy,mul_div_cancel₀ _ G.qp.ne']
    change b * log b ≤ _
    rw [move,ite_eq_left hy,le_div_iff₀ G.qp]
    rcases ((G.move_law h hl).pos (x,y)).eq_or_lt with hz|hp
    · have bz : b = 0 := hz.symm
      rw [bz,zero_mul,zero_mul]
      apply le_of_eq
      symm
      refine sum_eq_zero fun z hz' => ?_
      have le := single_le_sum (f := fun t => f (t,x)) (fun _ _ => hl.pos _) (show z ∈ S from hz')
      rw [tot,bz,mul_zero] at le
      simp [F,le_antisymm le (hl.pos _)]
    have ht : ∑ z ∈ S, (f (z,x)*log b + f (z,x) - b) ≤ ∑ z ∈ S, F (z,x) :=
      sum_le_sum fun z _ => tangent (hl.pos _) hp
    rw [sum_sub_distrib,sum_add_distrib,← sum_mul,tot,sum_const,nsmul_eq_mul,hc] at ht
    change _ ≤ ∑ z ∈ S, F (z,x)
    linarith only [ht]
  simp [move,hy]

end
end Entropic.Regular
