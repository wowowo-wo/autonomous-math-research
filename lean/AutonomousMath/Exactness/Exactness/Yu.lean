import Exactness.Packing
import Exactness.LawNear

namespace Exactness
open Classical Finset
variable {X : Type} [MetricSpace X]

def Yu (X : Type) [MetricSpace X] :=
  ∀ R ε : ℝ, 0 < R → 0 < ε →
    ∃ (S : ℝ) (A : X → Finset (X × ℕ)), 0 ≤ S ∧ (∀ x, (A x).Nonempty) ∧
      (∀ x, ∀ i ∈ A x, dist x i.1 ≤ S) ∧
      ∀ x y, dist x y ≤ R →
        ((A x \ A y).card : ℝ) + ((A y \ A x).card : ℝ) ≤ ε * ((A x ∩ A y).card : ℝ)

theorem Barycentric.yu {b : Bool} (h : Barycentric X b) : Yu X := by
  intro R ε hr he
  let δ := min (ε/4) (1/2)
  have hd : 0 < δ := lt_min (by linarith) (by norm_num)
  obtain ⟨I,q,S,c,hs,sq,bq,f,_⟩ := h (δ/(R+1)) (div_pos hd (by linarith))
  choose A ne mem _ using fun x => (f x).support
  obtain ⟨B,card,near,inter,sd⟩ := packing A S fun i x y hx hy =>
    sq i x y ((mem x i).mp hx) ((mem y i).mp hy)
  refine ⟨S,B,hs,fun x => card_pos.mp ((card x).symm ▸ card_pos.mpr (ne x)),near,?_⟩
  intro x y hxy
  rw [sd,sd,inter]
  exact yu_small (f x) (f y) _ _ (mem x) (mem y) he (bq.near hr hd x y hxy)
    (bq.near hr hd y x (by rwa [dist_comm]))

theorem Yu.barycentric (h : Yu X) : Barycentric X false := by
  intro η he
  have hd : 0 < η/2 := by linarith
  obtain ⟨S,A,hs,ne,rad,d⟩ := h (2/η) (η/2) (div_pos (by norm_num) he) hd
  let q := fun x => law (A x) (ne x)
  have fq := fun x => law_flat (A x) (ne x)
  refine ⟨X × ℕ,q,2*S,_,by linarith,?_,?_,fq,by simp⟩
  · intro i x y hx hy
    have hix : i ∈ A x := by by_contra hh; simp [q,law,hh] at hx
    have hiy : i ∈ A y := by by_contra hh; simp [q,law,hh] at hy
    linarith [rad x i hix,rad y i hiy,dist_triangle x i.1 y,dist_comm y i.1]
  intro x y
  by_cases hxy : dist x y ≤ 2/η
  · have k := law_near _ _ (ne x) (ne y) hd (by convert d x y hxy using 1 <;> congr 3 <;> ext i <;> simp)
    apply k.l1.trans
    linarith [mul_nonneg he.le (dist_nonneg (x:=x) (y:=y))]
  have hb : Close (q x) (q y) 1 := by
    intro J
    rw [← Row.finite_mass,← Row.finite_mass]
    linarith [(q x).charge.le_one J,(q y).charge.pos J]
  exact hb.l1.trans (by nlinarith [(div_lt_iff₀ he).mp (lt_of_not_ge hxy)])

theorem yu_iff_strong (X : Type) [MetricSpace X] : Yu X ↔ Barycentric X true :=
  ⟨fun h => (strong_iff X).mpr h.barycentric,Barycentric.yu⟩

end Exactness
