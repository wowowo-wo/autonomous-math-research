import SumRank.Addition

/-! # Sum products and replacement by a real line -/


namespace SumRank
noncomputable section
open Finset Equiv

variable {X Y : Type*} {d : X → X → ℝ} {e : Y → Y → ℝ}

theorem product_bound (r s : ℕ) {η : ℝ} (pos : 0 < η) (lt : η < 1) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N, ∀ (B T : ℝ), 0 ≤ B → 0 ≤ T →
      Lists d r ((1-η)*B) → Lists e s ((1-η)*T) →
      Lists (sumDist d e) n (B+T) := by
  obtain ⟨N,nn,f⟩ := assignment_sum r s pos lt
  refine ⟨N,nn,fun n hn B T nb nt a b x y => ?_⟩
  exact f n hn (fun u v : X × Y => d u.1 v.1) (fun u v => e u.2 v.2) B T nb nt
    (fun i j => a (Prod.fst ∘ i) (Prod.fst ∘ j))
    (fun i j => b (Prod.snd ∘ i) (Prod.snd ∘ j)) x y

theorem jl_bound (r s : ℕ) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N,
      ∀ {I : Type*} {J : Type*} (d : I → I → ℝ) (e : J → J → ℝ)
      (B T : ℝ), 0 ≤ B → 0 ≤ T →
      (∀ x y, d x y = d y x) → (∀ x y, e x y = e y x) →
      JL (sumDist d lineDist) r B → JL (sumDist e lineDist) s T →
      JL (sumDist d e) n (2*B+2*T) := by
  obtain ⟨N,nn,f⟩ := assignment_sum r s (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
  refine ⟨N,nn,fun n hn I J d e B T nb nt sd se p q => ?_⟩
  have l : Lists d r ((1-1/2)*(2*B)) := by
    rw [show (1-1/2)*(2*B) = B by ring]
    exact (line_iff nb sd).mp p
  have m : Lists e s ((1-1/2)*(2*T)) := by
    rw [show (1-1/2)*(2*T) = T by ring]
    exact (line_iff nt se).mp q
  apply Lists.jl
  exact f n hn (fun u v : I × J => d u.1 v.1) (fun u v => e u.2 v.2)
    (2*B) (2*T) (by linarith) (by linarith)
    (fun i j => l (Prod.fst ∘ i) (Prod.fst ∘ j))
    (fun i j => m (Prod.snd ∘ i) (Prod.snd ∘ j))

def FiniteTest (d : X → X → ℝ) : Prop := ∃ n ≥ 2, ∃ B ≥ 0, JL d n B

def ExactTest (d : X → X → ℝ) : Prop := ∃ n ≥ 2, JL d n 0

variable (sd : ∀ x y, d x y = d y x) (se : ∀ x y, e x y = e y x)
  (zd : ∀ x, d x x = 0) (ze : ∀ y, e y y = 0) (ud : Unbounded d) (ue : Unbounded e)
include sd se zd ze ud ue

theorem finite_iff : FiniteTest (sumDist d e) ↔
    FiniteTest (sumDist d lineDist) ∧ FiniteTest (sumDist e lineDist) := by
  constructor
  · rintro ⟨n,hn,B,nb,p⟩
    exact ⟨⟨n,hn,B,nb,(p.lists_left nb sd se ze ue).line⟩,
      ⟨n,hn,B,nb,(p.lists_right nb sd se zd ud).line⟩⟩
  rintro ⟨⟨r,_,B,nb,p⟩,⟨s,_,T,nt,q⟩⟩
  obtain ⟨N,nn,f⟩ := jl_bound r s
  exact ⟨N,nn,2*B+2*T,by linarith,f N le_rfl d e B T nb nt sd se p q⟩

theorem exact_iff : ExactTest (sumDist d e) ↔
    ExactTest (sumDist d lineDist) ∧ ExactTest (sumDist e lineDist) := by
  constructor
  · rintro ⟨n,hn,p⟩
    exact ⟨⟨n,hn,(p.lists_left le_rfl sd se ze ue).line⟩,
      ⟨n,hn,(p.lists_right le_rfl sd se zd ud).line⟩⟩
  rintro ⟨⟨r,_,p⟩,⟨s,_,q⟩⟩
  obtain ⟨N,nn,f⟩ := jl_bound r s
  exact ⟨N,nn,by simpa using f N le_rfl d e 0 0 le_rfl le_rfl sd se p q⟩

end
end SumRank
