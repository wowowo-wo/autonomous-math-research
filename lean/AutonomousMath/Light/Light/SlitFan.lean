import Light.SlitLegs
import Light.SlitFamily
import Light.SlitAssembly
import Light.ScaleCuts

namespace Light.Slit
open Set
variable {ρ L : ℝ} {n k : ℕ}

abbrev LegIndex (n : ℕ) := Bool × Fin (n+1)

noncomputable def active (ρ L : ℝ) (n : ℕ) (i : LegIndex n) : ℝ → Point :=
  leg ρ L n i.2.val i.1

/-- Disjoint cuts of arbitrarily prescribed fineness on the entire
concrete fan. The clearance is in the coordinate sup metric, hence
also holds in the Euclidean metric. -/
theorem fan_cuts (hp : 0 < ρ) (hl : 0 < L) (hn : 0 < n)
    (hk : 0 < k) (F : LegIndex n → Set ℝ) (fin : ∀ i, (F i).Finite)
    {B : ℝ} (cap : 0 < B) :
    ∃ (m : ℝ) (cuts : LegIndex n → Set Point), 0 < m ∧ m ≤ B ∧
      (∀ i, Layout m 0 (L/2) ((1-1/(2*(k:ℝ)))*(L/2)) (cuts i) ∧ Avoids (cuts i) (F i)) ∧
      ∀ i j, i ≠ j → ∀ p ∈ cuts i, ∀ q ∈ cuts j, ∀ s ∈ Icc p.1 p.2,
        ∀ t ∈ Icc q.1 q.2,
          2*m < dist (active ρ L n i s) (active ρ L n j t) := by
  have c : ∀ i, Continuous (active ρ L n i) := by
    rintro ⟨b,i⟩
    unfold active leg
    cases b <;> simp <;> constructor <;> fun_prop
  have r : 0 < 1-1/(2*(k:ℝ)) := by
    apply sub_pos.mpr
    exact (div_lt_one (by positivity)).mpr (by linarith [show (1:ℝ) ≤ k by exact_mod_cast hk])
  apply simultaneous _ _ c (fun _ => half_pos hl) _ F fin r (by simp;positivity) cap
  intro i j ne s hs t ht e
  obtain ⟨h₁,h₂,_⟩ := legs_disjoint hp hl hn hs ht e
  exact ne (Prod.ext h₁ (Fin.ext h₂))

variable {X : Type*} [MetricSpace X]

/-- The scale hypothesis for disk_neighborhood can now be supplied by
saved geometric insertions. Neither a transverse chain nor the separation
bound needs to be verified again in the final space. -/
theorem disk_of_drawings
    (h : ∀ m : ℕ, ∃ (N k : ℕ) (ρ : ℝ) (a b : X) (L : ℝ),
      m ≤ N ∧ 0 < k ∧ 0 < ρ ∧ ρ ≤ 1 ∧ ((N:ℝ) / ρ)^N ≤ k ∧
      Drawing ρ N (1 - 1/(2*(k:ℝ))) k a b L) :
    DiskRounds X (1/10) := by
  intro m
  obtain ⟨N,k,ρ,a,b,L,le,pos,hp,hr,depth,draw⟩ := h (m+1)
  refine ⟨N,k,ρ,a,b,L,Nat.le_of_succ_le le,pos,hp,hr,depth,?_⟩
  have p : 0 < N := Nat.zero_lt_of_lt le
  exact draw.rounds hp hr (by positivity)

end Light.Slit
