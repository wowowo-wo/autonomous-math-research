import Columns
import Counting
namespace Cooling65.Packing

-- Glue the time-summary and interval theorems. Input ranks need not be
-- contiguous per arm, but a nonempty side's stop is its largest old rank.
structure Rows where
  ids : List Nat
  nd : ids.Nodup
  l : Column
  r : Column
  vl : ∀ i, i<l.n → l.g i∈ids
  vr : ∀ i, i<r.n → r.g i∈ids
  c : Nat
  e : Nat
  h : Nat
  endpt : c≤h
  len : Nat → Nat
  k : Nat → Nat

variable (R : Rows)

def model : Instance :=
  ⟨R.ids,R.nd,R.l.n,R.r.n,R.e,R.len,fun a => charge R.c R.e R.h (R.k a),
    fun a => charge_mono R.c R.e R.h (R.k a) R.endpt⟩

theorem regular {i : Nat} (hi : R.k i=0) : Regular (model R) i := by
  intro a
  simp [model,charge,hi]

def original (i : Nat) : Job := ⟨raw R.l i,raw R.r i⟩

theorem packRows {I : Nat → List Nat} {t : Nat → Nat}
    (summ : ∀ i∈R.ids, Summary R.c R.e R.h (R.k i) (original R i) (I i) t)
    (mono : ∀ i j, i<j → t i≤t j)
    (right0 : ∀ i∈R.ids, ∀ nz : I i≠[], (original R i).l.w=0 → R.e=0 → R.c<t ((I i).min nz))
    (nd : ∀ i∈R.ids, (I i).Nodup)
    (fit : ∀ i∈R.ids, ∃ d, Layout (axis R.c R.e) t (I i) (R.len i) d) :
    ∃ J, Best (model R) J := by
  apply optimal (J:=both R.l R.r)
  apply intervalize _ _ _ rfl rfl R.vl R.vr
  exact fun i hi => (arm_iff (summ i hi) mono (right0 i hi) (nd i hi)).mp (fit i hi)

variable {s : Instance} {J : Plan}

def Used (s : Instance) (J : Plan) (a : Nat) :=
  a∈s.ids ∧ Regular s a ∧ (J a).l.w+(J a).r.w>0

-- Boundary data characterising a group numbering. For nonconsecutive
-- groups the intermediate split jobs are used as separators.
structure Grouping (s : Instance) (J : Plan) where
  g : Nat → Nat
  boundary : Nat → Nat
  cut : ∀ i j, Used s J i → Used s J j → g i < g j →
    ∀ z, g i ≤ z → z < g j → let b := boundary z
      b∈s.ids ∧ Regular s b ∧ Split (J b)
  prev : ∀ i j, Used s J i → Used s J j → g i+4 ≤ g j →
    i≠boundary (g i+1) ∧ Before (J i) (J (boundary (g i+1)))
  next : ∀ i j, Used s J i → Used s J j → g i+4 ≤ g j →
    After (J (boundary (g i+3))) (J j)
  chain : ∀ i j, Used s J i → Used s J j →
    ∀ z, g i ≤ z → z+1 < g j →
      boundary z ≠ boundary (z+1) ∧ Before (J (boundary z)) (J (boundary (z+1)))

variable (G : Grouping s J)

theorem lengths (best : Best s J) {a b : Nat} (u : Used s J a) (v : Used s J b)
    (gap : G.g a + 4 ≤ G.g b) : s.len a < s.len b := by
  have sep := G.cut a b u v (by omega)
  obtain ⟨hx,rx,sx⟩ := sep (G.g a+1) (by omega) (by omega)
  obtain ⟨hy,ry,sy⟩ := sep (G.g a+2) (by omega) (by omega)
  obtain ⟨hz,rz,sz⟩ := sep (G.g a+3) (by omega) (by omega)
  obtain ⟨ax,first⟩ := G.prev a b u v gap
  obtain ⟨xy,mid⟩ := G.chain a b u v (G.g a+1) (by omega) (by omega)
  obtain ⟨yz,last⟩ := G.chain a b u v (G.g a+2) (by omega) (by omega)
  exact fourGroups best u.1 v.1 hx hy hz ax xy yz u.2.1 v.2.1 rx ry rz sx sy sz
    first mid last (G.next a b u v gap) v.2.2

-- The frontier is the greatest group requested so far, including the
-- request about to be served. Each open group still owns an unserved arm.
theorem liveBound (best : Best s J) (frontierArm : Nat) (u : Used s J frontierArm)
    (openGroups : List Nat) (nd : openGroups.Nodup)
    (live : ∀ z∈openGroups, z ≤ G.g frontierArm ∧
      ∃ i, Used s J i ∧ G.g i=z ∧ s.len frontierArm ≤ s.len i) :
    openGroups.length ≤ 4 := by
  have narrow (z : Nat) (hz : z∈openGroups) :
      z ≤ G.g frontierArm ∧ G.g frontierArm < z+4 := by
    obtain ⟨bd,i,ui,gi,sz⟩ := live z hz
    refine ⟨bd,?_⟩
    by_cases gap : G.g i + 4 ≤ G.g frontierArm
    · have := lengths G best ui u gap; omega
    omega
  apply injectLen openGroups (fun z => G.g frontierArm-z) 4 nd
  · intro i hi; have := narrow _ hi; omega
  intro i hi j hj eq
  have := narrow _ hi
  have := narrow _ hj
  omega

-- An explicit bound for a memo table indexed by fixed-width words.
abbrev Word (N w : Nat) := Fin w → Fin (N+1)
def encode (N : Nat) : (w : Nat) → Word N w → Nat
  | 0,_ => 0
  | k+1,f => (f 0).val + (N+1)*encode N k (fun i => f i.succ)

theorem encBound (N w : Nat) (f : Word N w) : encode N w f < (N+1)^w := by
  induction w with
  | zero => simp [encode]
  | succ k ih =>
    have h := Nat.mul_le_mul_left (N+1) (Nat.succ_le_of_lt (ih (fun i => f i.succ)))
    rw [Nat.mul_succ] at h
    rw [encode,Nat.pow_succ,Nat.mul_comm ((N+1)^k)]
    have := (f 0).isLt
    omega

theorem encInj (N w : Nat) (f g : Word N w)
    (eq : encode N w f=encode N w g) : f=g := by
  induction w with
  | zero => funext i; exact Fin.elim0 i
  | succ k ih =>
    rw [encode,encode] at eq
    have a := (f 0).isLt
    have b := (g 0).isLt
    have tailEq : encode N k (fun i => f i.succ)=encode N k (fun i => g i.succ) := by
      by_cases lt : encode N k (fun i => f i.succ)<encode N k (fun i => g i.succ)
      · have z := Nat.mul_le_mul_left (N+1) (Nat.succ_le_of_lt lt)
        rw [Nat.mul_succ] at z
        omega
      by_cases gt : encode N k (fun i => g i.succ)<encode N k (fun i => f i.succ)
      · have z := Nat.mul_le_mul_left (N+1) (Nat.succ_le_of_lt gt)
        rw [Nat.mul_succ] at z
        omega
      omega
    rw [tailEq] at eq
    have e := ih _ _ tailEq
    funext i
    refine Fin.cases ?_ ?_ i
    · exact Fin.ext (by omega)
    intro j
    exact congrFun e j

-- 5 control fields and four groups of 6 interval pairs and one demand.
-- This counts keys, independently of any particular transition program.
theorem memoBound (N : Nat) :
    Cooling63.CoverBound (V:=Word N (5+4*(6*2+1))) ((N+1)^57) :=
  ⟨encode N _,encBound N _,encInj N _⟩

#print axioms packRows
#print axioms liveBound
#print axioms memoBound
end Cooling65.Packing

