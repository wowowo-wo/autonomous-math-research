import TripleReports.OmitBase

/-! # Pairs of metrics with a single exceptional triple -/

namespace TripleReports.Omit

variable {V : Type} {x y z : V} {R : ℝ}

/-- Agreement is required in all orderings of every triple except one. -/
def AgreeExcept (x y z : V) (R : ℝ) (d e : ArrayOn V) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ({i,j,k} : Set V) ≠ {x,y,z} →
    Near R (first (d i j) (d i k) (d j k)) (first (e i j) (e i k) (e j k)) ∧
    Near R (middle (d i j) (d i k) (d j k)) (middle (e i j) (e i k) (e j k))

private theorem cycle (a b c : V) : ({a,b,c} : Set V) = {c,a,b} := by
  rw [Set.pair_comm b c,Set.insert_comm a c]

private theorem other_pair {i j : V} (h : ({i,j,z} : Set V) ≠ {x,y,z}) :
    ({i,j} : Set V) ≠ {x,y} := by
  intro eq
  apply h
  rw [cycle i j z,cycle x y z,eq]

variable [Fintype V]

/-- Any three distinct labels can be the omitted triple. Both metrics
are fixed by clipping, and their ratio at `xy` is the full factor. -/
theorem extremizers (hn : 5 ≤ Fintype.card V) (hr : 1 ≤ R)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    ∃ d e : ArrayOn V, IsMetric d ∧ IsMetric e ∧ clip d = d ∧ clip e = e ∧
      d x y = fullFactor R * e x y ∧ AgreeExcept x y z R d e := by
  obtain ⟨d,e,hd,he,ha,eq,bd,be,other⟩ := base hr xy
  obtain ⟨u,hu,cu,du,su⟩ := star hn hd z bd
  obtain ⟨v,hv,cv,ev,sv⟩ := star hn he z be
  refine ⟨u,v,hu,hv,cu,cv,by rw [du x y xz yz,ev x y xz yz,eq],?_⟩
  have long : Near R (fullFactor R) (R^2+1) := by
    have factor : fullFactor R = R * (R^2+1) := by
      rw [fullFactor,mul_add,mul_one,← pow_succ']
    rw [factor]
    exact Examples.near_mul hr (by positivity)
  -- The short edge on a triple through z is the edge opposite z.
  have arm (i j : V) (ij : i ≠ j) (iz : i ≠ z) (jz : j ≠ z)
      (miss : ({i,j,z} : Set V) ≠ {x,y,z}) :
      Examples.Good R (u i j,v i j) (u i z,v i z) (u j z,v j z) := by
    rw [du i j iz jz,ev i j iz jz,su i iz,su j jz,sv i iz,sv j jz]
    exact Examples.good (Examples.Report.same (hd.nonneg i j) (bd i j))
      (Examples.Report.same (he.nonneg i j) (be i j)) (other i j ij (other_pair miss)) long
  intro i j k ij ik jk miss
  by_cases iz : i = z
  · subst i
    have h := (arm j k jk ij.symm ik.symm (by rw [cycle]; exact miss)).ab.bc
    rw [hu.symm z j,hu.symm z k,hv.symm z j,hv.symm z k]
    exact ⟨h.lo,h.mid⟩
  by_cases jz : j = z
  · subst j
    have h := (arm i k ik ij jk.symm (by rw [Set.pair_comm k z]; exact miss)).ab
    rw [hu.symm z k,hv.symm z k]
    exact ⟨h.lo,h.mid⟩
  by_cases kz : k = z
  · subst k
    have h := arm i j ij iz jz miss
    exact ⟨h.lo,h.mid⟩
  rw [du i j iz jz,du i k iz kz,du j k jz kz,ev i j iz jz,ev i k iz kz,ev j k jz kz]
  exact ha i j k ij ik jk

end TripleReports.Omit
