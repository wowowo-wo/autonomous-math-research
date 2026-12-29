import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Multicoloring.MagicClique

/-! Local arithmetic of ranks in three axes, in arbitrary characteristic.
The projections are not assumed self-adjoint. -/

namespace Multicoloring.Arithmetic

open Module
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

noncomputable def rk (p : End K V) := finrank K (LinearMap.range p)

theorem range_le {p q : End K V} (h : p * q = q) : LinearMap.range q ≤ LinearMap.range p := by
  rintro _ ⟨x,rfl⟩
  exact ⟨q x, LinearMap.congr_fun h x⟩

section
variable [FiniteDimensional K V]

theorem rk_le {p q : End K V} (h : p * q = q) : rk q ≤ rk p :=
  Submodule.finrank_mono (range_le h)

theorem rk_sum_le (p q : End K V) : rk (p+q) ≤ rk p + rk q := by
  unfold rk
  rw [← Submodule.finrank_sup_add_finrank_inf_eq]
  exact le_trans (Submodule.finrank_mono (LinearMap.range_add_le p q)) (Nat.le_add_right _ _)

theorem rk_sum {p q : End K V} (hp : p*p=p) (hq : q*q=q) (h : p*q=0) (k : q*p=0) :
    rk (p+q) = rk p + rk q := by
  have dis : Disjoint (LinearMap.range p) (LinearMap.range q) := by
    apply Submodule.disjoint_def.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
    calc p x = p (p x) := (LinearMap.congr_fun hp x).symm
         _ = p (q y) := by rw [hy]
         _ = 0 := LinearMap.congr_fun h y
  have eq : LinearMap.range (p+q) = LinearMap.range p ⊔ LinearMap.range q :=
    le_antisymm (LinearMap.range_add_le _ _)
      (sup_le (range_le (by rw [add_mul,hp,k,add_zero])) (range_le (by rw [add_mul,h,hq,zero_add])))
  unfold rk
  rw [eq, ← Submodule.finrank_sup_add_finrank_inf_eq, dis.eq_bot]
  simp

end

/-- Two adjacent axes and a vertex confined to their sum. -/
structure Band (a b p : End K V) : Prop where
  idem : p * p = p
  left : (a+b) * p = p
  right : p * (a+b) = p

/-- Three axes cut from a full clique. -/
structure Frame (K V : Type) [Field K] [AddCommGroup V] [Module K V] (d : ℕ) where
  a : End K V
  b : End K V
  c : End K V
  aa : a*a=a
  bb : b*b=b
  cc : c*c=c
  ab : a*b=0
  ba : b*a=0
  ac : a*c=0
  ca : c*a=0
  bc : b*c=0
  cb : c*b=0
  ra : rk a=d
  rb : rk b=d
  rc : rk c=d

variable {d : ℕ} {F : Frame K V d}

/-- The three forward cyclic ports. Each reverse is forced by the
two-port clique on the same axes. -/
structure Variable (F : Frame K V d) where
  p : End K V
  q : End K V
  r : End K V
  bp : Band F.a F.b p
  bq : Band F.b F.c q
  br : Band F.c F.a r
  rp : rk p = d
  rq : rk q = d
  rr : rk r = d
  total : p+q+r=F.a+F.b+F.c

variable {a b c p q r : End K V}

theorem Band.killL (h : Band a b p) (ca : c*a=0) (cb : c*b=0) : c*p=0 := by
  rw [← h.left, ← mul_assoc, mul_add, ca, cb, zero_add, zero_mul]

theorem Band.killR (h : Band a b p) (ac : a*c=0) (bc : b*c=0) : p*c=0 := by
  rw [← h.right, mul_assoc, add_mul, ac, bc, zero_add, mul_zero]

private theorem diag (hp : Band a b p) (hq : Band b c q) (hr : Band c a r)
    (aa : a*a=a) (ab : a*b=0) (ba : b*a=0) (ac : a*c=0) (ca : c*a=0)
    (bc : b*c=0) (cb : c*b=0) (tot : p+q+r=a+b+c) :
    a*p=p*a ∧ b*p=p*b ∧ a*p+a*r=a := by
  have left := congrArg (fun u => a*u) tot
  simp only [mul_add, aa, ab, ac, hq.killL ab ac, add_zero] at left
  have right := congrArg (fun u => u*a) tot
  simp only [add_mul, aa, ba, ca, hq.killR ba ca, add_zero] at right
  have apb := congrArg (fun u => u*b) left
  simp only [add_mul, mul_assoc, hr.killR cb ab, mul_zero, add_zero, ab] at apb
  have bpa := congrArg (fun u => b*u) right
  simp only [mul_add, ← mul_assoc, hr.killL bc ba, zero_mul, add_zero, ba] at bpa
  have eq : a*p=p*a := by
    calc a*p = a*p*a := by
           have e := congrArg (fun u => a*u) hp.right
           simp only [mul_add, ← mul_assoc, show a*p*b=0 by rw [mul_assoc]; exact apb, add_zero] at e
           exact e.symm
         _ = p*a := by
           have e := congrArg (fun u => u*a) hp.left
           simp only [add_mul, bpa, add_zero] at e
           exact e
  refine ⟨eq,?_,left⟩
  have h := hp.left.trans hp.right.symm
  rw [add_mul,mul_add,eq] at h
  exact add_left_cancel h

private theorem idem_mul (aa : a*a=a) (pp : p*p=p) (eq : a*p=p*a) :
    (a*p)*(a*p)=a*p := by
  rw [← mul_assoc, mul_assoc a p a, ← eq, ← mul_assoc, aa, mul_assoc, pp]

private theorem split_rank [FiniteDimensional K V] (aa : a*a=a) (bb : b*b=b)
    (ab : a*b=0) (ba : b*a=0) (pp : p*p=p) (ap : a*p=p*a) (bp : b*p=p*b) :
    rk ((a+b)*p) = rk (a*p) + rk (b*p) := by
  rw [add_mul]
  apply rk_sum (idem_mul aa pp ap) (idem_mul bb pp bp)
  · rw [← mul_assoc, mul_assoc a p b, ← bp, ← mul_assoc, ab, zero_mul, zero_mul]
  · rw [← mul_assoc, mul_assoc b p a, ← ap, ← mul_assoc, ba, zero_mul, zero_mul]

private theorem split_out [FiniteDimensional K V] (aa : a*a=a) (pp : p*p=p)
    (rr : r*r=r) (ap : a*p=p*a) (ar : a*r=r*a) (sum : a*p+a*r=a) :
    rk a = rk (a*p) + rk (a*r) := by
  have id := idem_mul aa pp ap
  have left := congrArg (fun u => a*p*u) sum
  rw [mul_add,id, show a*p*a = a*p by rw [mul_assoc, ← ap, ← mul_assoc, aa]] at left
  have right := congrArg (fun u => u*(a*p)) sum
  rw [add_mul,id, ← mul_assoc a a p, aa] at right
  have h := rk_sum id (idem_mul aa rr ar) (add_left_cancel (left.trans (add_zero _).symm))
    (add_left_cancel (right.trans (add_zero _).symm))
  rwa [sum] at h

namespace Variable
variable (A : Variable F)

theorem dp : F.a*A.p=A.p*F.a ∧ F.b*A.p=A.p*F.b ∧ F.a*A.p+F.a*A.r=F.a :=
  diag A.bp A.bq A.br F.aa F.ab F.ba F.ac F.ca F.bc F.cb A.total

theorem dq : F.b*A.q=A.q*F.b ∧ F.c*A.q=A.q*F.c ∧ F.b*A.q+F.b*A.p=F.b :=
  diag A.bq A.br A.bp F.bb F.bc F.cb F.ba F.ab F.ca F.ac (by
    rw [add_comm _ A.p,← add_assoc,A.total,add_assoc,add_comm F.a])

theorem dr : F.c*A.r=A.r*F.c ∧ F.a*A.r=A.r*F.a ∧ F.c*A.r+F.c*A.q=F.c :=
  diag A.br A.bp A.bq F.cc F.ca F.ac F.cb F.bc F.ab F.ba (by
    rw [add_assoc,add_comm A.r,A.total,add_comm _ F.c,add_assoc])

noncomputable def size := rk (F.a*A.r)

noncomputable def back10 := F.a+F.b-A.p
noncomputable def back21 := F.b+F.c-A.q
noncomputable def back02 := F.c+F.a-A.r

variable [FiniteDimensional K V]

theorem sizes :
    rk (F.a*A.p) + A.size = d ∧ rk (F.b*A.p) = A.size ∧
    rk (F.b*A.q) + A.size = d ∧ rk (F.c*A.q) = A.size := by
  have ha := split_out F.aa A.bp.idem A.br.idem A.dp.1 A.dr.2.1 A.dp.2.2
  have hb := split_out F.bb A.bq.idem A.bp.idem A.dq.1 A.dp.2.1 A.dq.2.2
  have hp := split_rank F.aa F.bb F.ab F.ba A.bp.idem A.dp.1 A.dp.2.1
  have hq := split_rank F.bb F.cc F.bc F.cb A.bq.idem A.dq.1 A.dq.2.1
  rw [A.bp.left,A.rp] at hp
  rw [A.bq.left,A.rq] at hq
  rw [F.ra] at ha
  rw [F.rb] at hb
  unfold size
  omega

theorem le : A.size ≤ d := Nat.le.intro (by rw [add_comm]; exact A.sizes.1)

omit [FiniteDimensional K V] in
theorem force (h : F.a*A.p=0) : A.size=d := by
  have eq := A.dp.2.2
  rw [h,zero_add] at eq
  rw [size,eq,F.ra]

omit [FiniteDimensional K V] in
theorem a10 : F.a*A.back10=F.a*A.r := by
  rw [back10,mul_sub,mul_add,F.aa,F.ab,add_zero]
  exact sub_eq_of_eq_add' A.dp.2.2.symm

omit [FiniteDimensional K V] in
theorem a02 : F.a*A.back02=F.a*A.p := by
  rw [back02,mul_sub,mul_add,F.ac,F.aa,zero_add]
  exact sub_eq_of_eq_add A.dp.2.2.symm

omit [FiniteDimensional K V] in
theorem b21 : F.b*A.back21=F.b*A.p := by
  rw [back21,mul_sub,mul_add,F.bb,F.bc,add_zero]
  exact sub_eq_of_eq_add' A.dq.2.2.symm

omit [FiniteDimensional K V] in
private theorem readA {Z : End K V} (h : A.back02*Z=0) :
    (F.a*A.r)*Z=F.a*Z := by
  have eq := congrArg (fun u => u*Z) A.dp.2.2
  rw [add_mul, ← A.a02, mul_assoc F.a A.back02, h, mul_zero, zero_add] at eq
  exact eq

omit [FiniteDimensional K V] in
private theorem readB {Z : End K V} (h : A.back21*Z=0) :
    (F.b*A.p)*Z=0 := by rw [← A.b21,mul_assoc,h,mul_zero]

/-- A comparison vertex on axes zero and one. -/
theorem compare (B : Variable F) (Z : End K V)
    (rank : rk Z = d) (supp : (F.a+F.b)*Z=Z)
    (ha : A.back02*Z=0) (hb : B.back21*Z=0) : B.size ≤ A.size := by

  have useB := congrArg (fun u => u*Z) B.dq.2.2
  rw [add_mul,B.readB hb, add_zero] at useB
  have eq : (F.a*A.r + F.b*B.q)*Z=Z := by
    rw [add_mul,A.readA ha,useB,← add_mul,supp]
  have h := (rk_le eq).trans (rk_sum_le _ _)
  rw [rank] at h
  have eqB := B.sizes
  unfold size at *
  omega

omit [FiniteDimensional K V] in
private theorem contains (B : Variable F) (h : A.p*B.r=0) :
    (F.a*A.r)*(F.a*B.r)=F.a*B.r := by
  have eq := congrArg (fun u => u*B.r) A.dp.2.2
  rw [add_mul,mul_assoc F.a A.p,h,mul_zero,zero_add] at eq
  rw [← mul_assoc, mul_assoc F.a A.r F.a, ← A.dr.2.1, ← mul_assoc F.a F.a, F.aa]
  exact eq

/-- The disjoint inclusions on the first axis. -/
theorem sum_le (B C : Variable F)
    (ac : C.p*A.r=0) (bc : C.p*B.r=0)
    (ab : A.back10*B.r=0) (ba : B.r*A.back10=0) :
    A.size+B.size ≤ C.size := by
  have ax : F.a*(F.a*A.r)=F.a*A.r := by rw [← mul_assoc,F.aa]
  have bx : F.a*(F.a*B.r)=F.a*B.r := by rw [← mul_assoc,F.aa]
  have h : (F.a*A.r)*(F.a*B.r)=0 := by
    rw [A.dr.2.1, mul_assoc, bx, ← mul_assoc, ← A.dr.2.1, ← A.a10, mul_assoc, ab, mul_zero]
  have k : (F.a*B.r)*(F.a*A.r)=0 := by
    rw [B.dr.2.1, mul_assoc, ax, ← A.a10, ← mul_assoc, ← B.dr.2.1,
      mul_assoc, ba, mul_zero]
  have eq : (F.a*C.r)*(F.a*A.r+F.a*B.r) = F.a*A.r+F.a*B.r := by
    rw [mul_add,C.contains A ac,C.contains B bc]
  unfold size
  rw [← rk_sum (idem_mul F.aa A.br.idem A.dr.2.1) (idem_mul F.aa B.br.idem B.dr.2.1) h k]
  exact rk_le eq

/-- The mixed vertex enforcing the opposite inequality. -/
theorem le_sum (B C : Variable F) (Z : End K V) (rank : rk Z=d)
    (supp : (F.a+F.b+F.c)*Z=Z) (ha : A.back02*Z=0)
    (hc : C.p*Z=0) (hb : B.r*Z=0) : C.size ≤ A.size+B.size := by
  have useB := congrArg (fun u => u*Z) B.dr.2.2
  rw [add_mul,mul_assoc F.c B.r,hb,mul_zero,zero_add] at useB
  have useC := congrArg (fun u => u*Z) C.dq.2.2
  rw [add_mul,mul_assoc F.b C.p,hc,mul_zero,add_zero] at useC
  have eq : (F.a*A.r+F.b*C.q+F.c*B.q)*Z=Z := by
    rw [add_mul,add_mul,A.readA ha,useC,useB,← add_mul,← add_mul,supp]
  have h := (rk_le eq).trans ((rk_sum_le _ _).trans (Nat.add_le_add_right (rk_sum_le _ _) _))
  rw [rank] at h
  have eqB := B.sizes
  have eqC := C.sizes
  unfold size at *
  omega

end Variable
end Multicoloring.Arithmetic
