import Exactness.Paracompact
import Exactness.Uniform

namespace Exactness
open Classical Finset
variable {X : Type} [MetricSpace X]

def Barycentric (X : Type) [MetricSpace X] (balls : Bool) :=
  ∀ η : ℝ, 0 < η → ∃ (I : Type) (q : X → Row I) (S : ℝ) (c : X → ℝ),
    0 ≤ S ∧ Controlled q S ∧ Slow q η ∧ (∀ x, Flat (q x) (c x)) ∧
    (balls = true → Balls q η)

theorem Barycentric.ordinary {b : Bool} (h : Barycentric X b) : CDV X true b := by
  intro η he
  obtain ⟨I,q,S,c,hS,sq,l,f,a⟩ := h η he
  exact ⟨I,q,S,hS,sq,l,fun _ x => (f x).1,a⟩

theorem Barycentric.oscillation {b : Bool} (h : Barycentric X b) (R ε : ℝ)
    (hr : 0 < R) (he : 0 < ε) :
    ∃ (I : Type) (q : X → Row I) (L : ℝ) (r : X → ℝ), 0 ≤ L ∧
      Controlled q L ∧ (∀ x, Flat (q x) (r x)) ∧ Osc q R ε := by
  let a := min (ε/8) (1/2)
  have ha : 0 < a := lt_min (by linarith) (by norm_num)
  have hb : a ≤ 1/2 := min_le_right _ _
  have hc : a ≤ ε/8 := min_le_left _ _
  obtain ⟨S,p,hs,fp,sp,bp⟩ := h.ordinary.exact.simplicial R (1/8) hr (by norm_num)
  let δ := 3*(a/2)/16
  have hd : 0 < δ := by unfold δ; linarith
  obtain ⟨I,u,T,c,ht,su,l,f,_⟩ := h (δ/(S+R+1)) (div_pos hd (by linarith))
  have bu := Slow.near (R := S+R) (by linarith) hd l
  have fu := fun x => (f x).1
  obtain ⟨m,_,fm,sm,env⟩ := centers (a := a/2) p u fp fu sp bp
    fun z x hzx => bu z x (by linarith)
  let v := fun x i => if m x i = 0 then (0:ℝ) else 1
  have hv (x i) : 0 ≤ v x i := by unfold v; split <;> norm_num
  have fv (x) : ∃ J : Finset I, ∀ i, i ∉ J → v x i = 0 := by
    obtain ⟨J,hJ⟩ := fm x
    exact ⟨J,fun i hi => by simp [v,hJ i hi]⟩
  have ev : ∀ x, ∃ e : I → ℝ, (∀ i, 0 ≤ e i) ∧ (∀ J : Finset I, ∑ i ∈ J, e i ≤ a) ∧
      ∀ y, dist x y ≤ R → ∀ i, |c x*v y i - (u x).weight i| ≤ e i := by
    intro x
    obtain ⟨e,en,eb,ec⟩ := env x
    refine ⟨fun i => 2*e i,fun i => mul_nonneg (by norm_num) (en i),?_,?_⟩
    · intro J
      rw [← mul_sum]
      linarith [eb J]
    intro y hy i
    obtain ⟨z,hz,hzi⟩ := sm y i
    have hxz : dist x z ≤ S+R := by linarith [dist_triangle x y z]
    have cmp := (f x).compare (f z) (bu x z hxz) (bu z x (by rwa [dist_comm]))
      (by unfold δ; linarith)
    have e' := ec y hy i
    rw [hzi] at e'
    have t := ((f x).round (f z) cmp i).trans (mul_le_mul_of_nonneg_left e' (by norm_num))
    simpa [v,hzi,mul_ite] using t
  obtain ⟨q,r,fq,rp,sq,ho⟩ := rescale hr he ha hb hc u fu v hv fv c (fun x => (f x).2.1) ev
  refine ⟨I,q,2*S+T,r,by linarith,?_,?_,ho⟩
  · have lift (x i) (hx : (q x).weight i ≠ 0) : ∃ z, dist x z ≤ S ∧ (u z).weight i ≠ 0 := by
      obtain ⟨z,hz,hzi⟩ := sm x i
      refine ⟨z,hz,fun h => hx ?_⟩
      simp [sq,v,hzi,h]
    intro i x y hx hy
    obtain ⟨z,hz,hzi⟩ := lift x i hx
    obtain ⟨w,hw,hwi⟩ := lift y i hy
    linarith [su i z w hzi hwi,dist_triangle x z y,dist_triangle z w y,dist_comm w y]
  intro x
  refine ⟨fq x,rp x,?_⟩
  intro i
  rw [sq]
  unfold v
  split <;> simp

theorem strong_iff (X : Type) [MetricSpace X] : Barycentric X true ↔ Barycentric X false := by
  constructor
  · intro h η he
    obtain ⟨I,q,S,c,hS,sq,l,f,_⟩ := h η he
    exact ⟨I,q,S,c,hS,sq,l,f,by simp⟩
  intro h η he
  obtain ⟨I,q,L,r,hl,sq,fq,ho⟩ := h.oscillation (2/η) (min (η/2) (1/2)) (div_pos (by norm_num) he)
    (lt_min (by linarith) (by norm_num))
  obtain ⟨l,r'⟩ := ho.upgrade he (fun x => (fq x).1)
  exact ⟨I,q,L,r,hl,sq,l,fq,fun _ => r'⟩

end Exactness
