import Multicoloring.ArithmeticGraph
import Multicoloring.ArithmeticRanks
import Multicoloring.Minrank

/-! Extraction of exact integer solutions from any rank-three fitting. -/

namespace Multicoloring.Arithmetic.Data

open Module
variable {ι κ : Type} {g : Data ι κ} {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {d n : ℕ} [FiniteDimensional K V]

structure Model (g : Data ι κ) (K V : Type) [Field K] [AddCommGroup V] [Module K V] (d : ℕ) where
  p : Vertex ι κ → End K V
  idem : ∀ i, p i * p i = p i
  rank : ∀ i, rk (p i) = d
  kill : ∀ {i j}, j ∈ g.adj i → p i * p j = 0

namespace Model

variable (m : Model g K V d) {x y z : Vertex ι κ}

theorem triple (xy : y ∈ g.adj x) (yz : z ∈ g.adj y) (zx : x ∈ g.adj z) :
    rk (m.p x + m.p y + m.p z) = 3*d ∧
    (m.p x + m.p y + m.p z)*(m.p x + m.p y + m.p z) = m.p x + m.p y + m.p z := by
  have id : (m.p x+m.p y)*(m.p x+m.p y)=m.p x+m.p y := by
    rw [add_mul,mul_add,mul_add,m.idem,m.idem,m.kill xy,m.kill (g.symm xy),zero_add,add_zero]
  have a : (m.p x+m.p y)*m.p z=0 := by rw [add_mul,m.kill (g.symm zx),m.kill yz,zero_add]
  have b : m.p z*(m.p x+m.p y)=0 := by rw [mul_add,m.kill zx,m.kill (g.symm yz),zero_add]
  constructor
  · rw [rk_sum id (m.idem z) a b,rk_sum (m.idem x) (m.idem y) (m.kill xy) (m.kill (g.symm xy)),
      m.rank,m.rank,m.rank]
    omega
  · rw [add_mul,mul_add,id,a,mul_add,m.idem,b,zero_add,add_zero]

include m in
theorem bound : 3*d ≤ finrank K V := by
  have h := (m.triple (g.contains.axes 0 1 (by decide)) (g.contains.axes 1 2 (by decide))
    (g.contains.axes 2 0 (by decide))).1
  rw [← h]
  exact Submodule.finrank_le _

variable (dim : finrank K V = 3*d)
include dim

theorem sat (xy : y ∈ g.adj x) (yz : z ∈ g.adj y) (zx : x ∈ g.adj z) :
    m.p x+m.p y+m.p z=1 := by
  obtain ⟨rank,id⟩ := m.triple xy yz zx
  have full : LinearMap.range (m.p x+m.p y+m.p z) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (rank.trans dim.symm)
  apply LinearMap.ext
  intro t
  obtain ⟨u,rfl⟩ := LinearMap.range_eq_top.mp full t
  exact LinearMap.congr_fun id u

theorem axes : m.p (axis 0)+m.p (axis 1)+m.p (axis 2)=1 :=
  m.sat dim (g.contains.axes 0 1 (by decide)) (g.contains.axes 1 2 (by decide))
    (g.contains.axes 2 0 (by decide))

theorem band (xy : y ∈ g.adj x) (yz : z ∈ g.adj y) (zx : x ∈ g.adj z)
    {u} (h : z ∈ g.adj u) : Band (m.p x) (m.p y) (m.p u) := by
  have e := m.sat dim xy yz zx
  refine ⟨m.idem u,?_,?_⟩
  · have a := congrArg (fun v => v*m.p u) e
    rw [add_mul,m.kill (g.symm h),add_zero,one_mul] at a
    exact a
  · have a := congrArg (fun v => m.p u*v) e
    rw [mul_add,m.kill h,add_zero,mul_one] at a
    exact a

omit dim in
def frame : Frame K V d where
  a := m.p (axis 0)
  b := m.p (axis 1)
  c := m.p (axis 2)
  aa := m.idem _
  bb := m.idem _
  cc := m.idem _
  ab := m.kill (g.contains.axes 0 1 (by decide))
  ba := m.kill (g.contains.axes 1 0 (by decide))
  ac := m.kill (g.contains.axes 0 2 (by decide))
  ca := m.kill (g.contains.axes 2 0 (by decide))
  bc := m.kill (g.contains.axes 1 2 (by decide))
  cb := m.kill (g.contains.axes 2 1 (by decide))
  ra := m.rank _
  rb := m.rank _
  rc := m.rank _

def value (dim : finrank K V = 3*d) (l : Label ι κ) : Variable m.frame where
  p := m.p (port l 0 1)
  q := m.p (port l 1 2)
  r := m.p (port l 2 0)
  bp := m.band dim (g.contains.axes 0 1 (by decide)) (g.contains.axes 1 2 (by decide))
    (g.contains.axes 2 0 (by decide)) (g.contains.support l 0 1 2 (by decide) (by decide))
  bq := m.band dim (g.contains.axes 1 2 (by decide)) (g.contains.axes 2 0 (by decide))
    (g.contains.axes 0 1 (by decide)) (g.contains.support l 1 2 0 (by decide) (by decide))
  br := m.band dim (g.contains.axes 2 0 (by decide)) (g.contains.axes 0 1 (by decide))
    (g.contains.axes 1 2 (by decide)) (g.contains.support l 2 0 1 (by decide) (by decide))
  rp := m.rank _
  rq := m.rank _
  rr := m.rank _
  total := (m.sat dim (g.contains.first l) (g.contains.second l) (g.contains.third l)).trans
    (m.axes dim).symm

theorem reverse (l : Label ι κ) (i j k : Fin 3) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) :
    m.p (axis i)+m.p (axis j)-m.p (port l i j)=m.p (port l j i) := by
  have a := m.sat dim (g.contains.axes i j ij) (g.contains.axes j k jk) (g.contains.axes k i ki)
  have b := m.sat dim (g.contains.reverse l i j ij) (g.contains.support l j i k jk ki.symm)
    (g.symm (g.contains.support l i j k ki.symm jk))
  exact sub_eq_of_eq_add' (add_right_cancel (a.trans b.symm))

theorem back10 (l : Label ι κ) : (m.value dim l).back10=m.p (port l 1 0) :=
  m.reverse dim l 0 1 2 (by decide) (by decide) (by decide)
theorem back21 (l : Label ι κ) : (m.value dim l).back21=m.p (port l 2 1) :=
  m.reverse dim l 1 2 0 (by decide) (by decide) (by decide)
theorem back02 (l : Label ι κ) : (m.value dim l).back02=m.p (port l 0 2) :=
  m.reverse dim l 2 0 1 (by decide) (by decide) (by decide)

theorem compare (k : κ) (i : Fin 3) (b : Bool) :
    (m.value dim (g.side k i (!b))).size ≤ (m.value dim (g.side k i b)).size := by
  refine Variable.compare _ _ (m.p (check k i b)) (m.rank _) ?_ ?_ ?_
  · exact (m.band dim (g.contains.axes 0 1 (by decide)) (g.contains.axes 1 2 (by decide))
      (g.contains.axes 2 0 (by decide)) (g.contains.restrict k i b)).left
  · rw [m.back02 dim]
    exact m.kill (g.symm (g.contains.cmpA k i b))
  · rw [m.back21 dim]
    exact m.kill (g.symm (g.contains.cmpB k i b))

theorem copy (k : κ) (i : Fin 3) :
    (m.value dim (.inl (g.D k i))).size = (m.value dim (.inr (k,i))).size :=
  le_antisymm (m.compare dim k i true) (m.compare dim k i false)

theorem add (k : κ) :
    (m.value dim (.inr (k,0))).size + (m.value dim (.inr (k,1))).size =
      (m.value dim (.inr (k,2))).size := by
  apply le_antisymm
  · refine Variable.sum_le _ _ _ (m.kill (g.symm (g.contains.ac k)))
      (m.kill (g.symm (g.contains.bc k))) ?_ ?_
    · rw [m.back10 dim]
      exact m.kill (g.contains.ab k)
    · rw [m.back10 dim]
      exact m.kill (g.symm (g.contains.ab k))
  · refine Variable.le_sum _ _ _ (m.p (mix k)) (m.rank _) ?_ ?_
      (m.kill (g.symm (g.contains.mixC k))) (m.kill (g.symm (g.contains.mixB k)))
    · change (m.p (axis 0)+m.p (axis 1)+m.p (axis 2))*m.p (mix k)=_
      rw [m.axes dim,one_mul]
    · rw [m.back02 dim]
      exact m.kill (g.symm (g.contains.mixA k))

theorem extract : g.Solves d 0 (fun i => (m.value dim (.inl i)).size) := by
  refine ⟨fun _ => Variable.le _, Variable.force _ (m.kill g.contains.full), ?_⟩
  intro k
  dsimp only
  rw [m.copy dim k 0,m.copy dim k 1,m.copy dim k 2,m.add dim,add_zero]
  exact ⟨le_rfl,le_rfl⟩

end Model

variable [Finite ι] [Finite κ] (g : Data ι κ)

theorem model (fit : BlockFit K g.adj d n) : Nonempty (Model g K (Fin n → K) d) := by
  obtain ⟨W,hW⟩ := blockFit_iff.mp fit
  obtain ⟨p,hp,idem,kill⟩ := Magic.projections hW
  exact ⟨p,idem,fun i => by rw [rk,hp]; exact hW.1 i,fun {_ _} h => kill _ _ h⟩

theorem lower_bound (fit : BlockFit K g.adj d n) : 3*d ≤ n := by
  obtain ⟨m⟩ := g.model fit
  simpa using m.bound

theorem lower (fit : BlockFit K g.adj d (3*d)) : ∃ x, g.Solves d 0 x := by
  obtain ⟨m⟩ := g.model fit
  exact ⟨_,m.extract (by simp)⟩

theorem order :
    Nat.card (Vertex ι κ) = 3 + 9*Nat.card ι + 34*Nat.card κ := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  simp [Vertex,Label,Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_prod]
  omega

end Multicoloring.Arithmetic.Data
