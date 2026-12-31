import Exactness.Centers
import Exactness.Scale
import Exactness.Consequences
import Exactness.Simplicial

namespace Exactness
open Classical Finset
variable {X : Type} [MetricSpace X]

theorem rescale {Y : Type} {R ε a : ℝ} (hr : 0 < R) (he : 0 < ε)
    (ha : 0 < a) (hb : a ≤ 1/2) (hc : a ≤ ε/8)
    (u : X → Row Y) (fu : ∀ x, (u x).Finite)
    (m : X → Y → ℝ) (hm : ∀ x i, 0 ≤ m x i)
    (fm : ∀ x, ∃ J : Finset Y, ∀ i, i ∉ J → m x i = 0)
    (c : X → ℝ) (cp : ∀ x, 0 < c x)
    (env : ∀ x, ∃ e : Y → ℝ, (∀ i, 0 ≤ e i) ∧ (∀ I : Finset Y, ∑ i ∈ I, e i ≤ a) ∧
        ∀ y, dist x y ≤ R → ∀ i, |c x*m y i - (u x).weight i| ≤ e i) :
    ∃ (q : X → Row Y) (r : X → ℝ), (∀ x, (q x).Finite) ∧ (∀ x, 0 < r x) ∧
      (∀ x i, (q x).weight i = r x*m x i) ∧ Osc q R ε := by
  choose e en eb ec using env
  choose q r fq rp sq bq using fun x => scale (m x) (hm x) (fm x) ha.le (by linarith)
    (cp x) (u x) (fu x) (e x) (eb x) (ec x x (by simpa using hr.le))
  refine ⟨q,r,fq,rp,sq,?_⟩
  intro x
  have hd : 0 < 1-a := by linarith
  refine ⟨fun i => 2*((e x i + a*(u x).weight i)/(1-a)),?_,?_,?_⟩
  · intro i
    exact mul_nonneg (by norm_num) (div_nonneg
      (add_nonneg (en x i) (mul_nonneg ha.le ((u x).pos _))) hd.le)
  · intro I
    rw [← mul_sum,sum_congr rfl (fun i _ => div_eq_mul_inv (e x i + a*(u x).weight i) (1-a)),← sum_mul,← div_eq_mul_inv,sum_add_distrib,← mul_sum,← mul_div_assoc]
    apply (div_le_iff₀ hd).mpr
    have l := (u x).charge.le_one I
    rw [Row.finite_mass] at l
    nlinarith [eb x I,mul_le_mul_of_nonneg_left l ha.le,mul_le_mul_of_nonneg_left hb he.le]
  intro y hy z hz i
  have l := bq y (u x) (fu x) (c x) (cp x) (e x) (eb x) (ec x y hy) i
  have r := bq z (u x) (fu x) (c x) (cp x) (e x) (eb x) (ec x z hz) i
  rw [abs_le] at l r ⊢
  constructor <;> linarith

theorem Exact.oscillation (h : Exact X) (R ε : ℝ) (hr : 0 < R) (he : 0 < ε) :
    ∃ (L : ℝ) (q : X → Row X), 0 ≤ L ∧ (∀ x, (q x).Finite) ∧
      (∀ x i, L < dist x i → (q x).weight i = 0) ∧ Osc q R ε := by
  let a := min (ε/8) (1/2)
  have ha : 0 < a := lt_min (by linarith) (by norm_num)
  have hb : a ≤ 1/2 := min_le_right _ _
  have hc : a ≤ ε/8 := min_le_left _ _
  obtain ⟨S,p,hs,fp,sp,bp⟩ := h.simplicial R (1/8) hr (by norm_num)
  obtain ⟨T,u,ht,fu,su,bu⟩ := h.simplicial (S+1) (3*a/16) (by linarith) (by linarith)
  obtain ⟨m,hm,fm,sm,env⟩ := centers (a := a) p u fp fu sp bp
    fun z x hzx => bu z x (by linarith)
  obtain ⟨q,r,fq,_,sq,ho⟩ := rescale hr he ha hb hc u fu m hm fm
    (fun _ => 1) (fun _ => by norm_num) (by simpa using env)
  refine ⟨S+T,q,add_nonneg hs ht,fq,?_,ho⟩
  intro x i hi
  obtain ⟨z,hz,e⟩ := sm x i
  rw [sq,e,su z i (by linarith [dist_triangle x z i]),mul_zero]

end Exactness
