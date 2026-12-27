import R008Counting
open Cooling63
namespace Arcs
set_option maxHeartbeats 1000000

def gap (a b : Nat) := a-b+(b-a)
def spread (N u v a b : Nat) := gap a b < gap u v ∧ gap a b + gap u v < N
def stamp (m i : Nat) := min i m

structure Packing (N m t : Nat) (x : Nat → Nat) : Prop where
  start : x 0 = 0
  bound : ∀ i, i ≤ m+1 → x i < N
  sep : ∀ i j, i ≤ m+1 → j ≤ m+1 → x i ≠ x j →
    spread N (x i) (x j) (stamp m i) (stamp m j)
  same : ∀ i j, i < j → j ≤ m+1 → x i = x j →
    1 ≤ t ∧ (stamp m j = stamp m i ∨ 2 ≤ t) ∧ stamp m j ≤ stamp m i + 1
  triple : x (m-1) = x m → x m = x (m+1) → 3 ≤ t

def spare (m t : Nat) :=
  if m=1 ∧ t=2 then 1 else if m=2 ∧ t=3 then 2 else t

def arc (m z x u : Nat) := if x ≤ z then x-u else x+u-2*m

variable {N m t : Nat} {x : Nat → Nat}

theorem interior (h : Packing N m t x) (hm : 1 ≤ m) (e i : Nat) (he : m ≤ e)
    (he' : e ≤ m+1) (hz : x e ≠ 0) (hi : i ≤ m+1)
    (ha : x i = 0 → i=0) (hb : x i = x e → i=e) :
    let y := arc m (x e) (x i) (stamp m i)
    y < N-2*m ∧ (x i ≤ x e → y + stamp m i = x i ∧ y ≤ x e - m) ∧
      (x e < x i → y + 2*m = x i + stamp m i ∧ x e - m < y) := by
  have s := h.start
  have far := h.sep 0 e (by omega) he' (by omega)
  have a := h.sep 0 i (by omega) hi
  have b := h.sep i e hi he'
  simp only [spread,stamp,gap] at *
  dsimp [arc]
  by_cases l : x i = 0
  · specialize ha l; rw [ite_eq_left (by omega)]; omega
  specialize a (by omega)
  by_cases r : x i = x e
  · specialize hb r; rw [ite_eq_left (by omega)]; omega
  specialize b r
  split <;> omega

def ordinary (x : Nat → Nat) (e i : Nat) := (x i = 0 → i = 0) ∧ (x i = x e → i = e)

def reserve (m _e i : Nat) :=
  if i ≥ m then 0 else if i=1 then 1 else 2

theorem boundArc (h : Packing N m t x) (hm : 1 ≤ m)
    (e : Nat) (he : m ≤ e) (he' : e ≤ m+1) (hz : x e ≠ 0)
    (hd : x (m-1) = x e → x m = x (m+1))
    (hm1 : m = 1 → t ≤ 2) :
    3*m+2 ≤ N + spare m t := by
  classical
  have s := h.start
  have far := h.sep 0 e (by omega) he' (by omega)
  have big : 2*m+2 ≤ N := by simp only [spread,stamp,gap] at far; omega
  have extra (i : Nat) (hi : i ≤ m+1) (out : ¬ ordinary x e i) :
      reserve m e i < spare m t ∧
      ((m ≤ i ∧ i ≠ e) ∨ (i=1 ∧ i<m) ∨ (i=m-1 ∧ 1 < i)) := by
    unfold ordinary at out
    by_cases a : x i = 0 ∧ i ≠ 0
    · have u := h.same 0 i (by omega) hi (by omega)
      unfold stamp at u
      unfold reserve spare
      grind
    have b : x i = x e ∧ i ≠ e := by omega
    by_cases j : i < m
    · have u := h.same i e (by omega) he' b.1
      unfold stamp at u
      have ie : i = m-1 := by omega
      have d := hd (by rw [← ie]; exact b.1)
      have tri := h.triple (by rw [← ie,b.1]; rcases show e=m ∨ e=m+1 by omega with rfl|rfl <;> omega) d
      unfold reserve spare
      grind
    have z : x m = x (m+1) := by
      rcases show i=m ∨ i=m+1 by omega with u|u <;>
        rcases show e=m ∨ e=m+1 by omega with v|v <;> rw [u,v] at b <;> omega
    have u := h.same m (m+1) (by omega) (by omega) z
    unfold reserve spare
    grind

  let code := fun i => if ordinary x e i then arc m (x e) (x i) (stamp m i)
      else N-2*m+reserve m e i
  have bd (i) (hi : i < m+2) : code i < N-2*m+spare m t := by
    unfold code
    split
    · rename_i o
      have := (interior h hm e i he he' hz (by omega) o.1 o.2).1
      omega
    · rename_i out
      have := (extra i (by omega) out).1
      omega
  have distinct (i j : Nat) (ij : i < j) (hj : j < m+2) (eq : code i = code j) : False := by
    unfold code at eq
    split at eq <;> rename_i oi
    · have li := interior h hm e i he he' hz (by omega) oi.1 oi.2
      split at eq <;> rename_i oj
      · have lj := interior h hm e j he he' hz (by omega) oj.1 oj.2
        have same : x i = x j ∧ stamp m i = stamp m j := by
          have sep := h.sep i j (by omega) (by omega)
          unfold spread gap at sep
          by_cases a : x i ≤ x e <;> by_cases b : x j ≤ x e <;> omega
        have im : i=m := by unfold stamp at same; omega
        have jm : j=m+1 := by unfold stamp at same; omega
        rcases show e=i ∨ e=j by omega with rfl|rfl
        · have := oj.2 same.1.symm; omega
        · have := oi.2 same.1; omega
      · omega
    · split at eq <;> rename_i oj
      · have lj := interior h hm e j he he' hz (by omega) oj.1 oj.2
        omega
      have a := (extra i (by omega) oi).2
      have b := (extra j (by omega) oj).2
      unfold reserve at eq
      grind
  let g (i : Nat) : Fin (N-2*m+spare m t) :=
    if ht : i<m+2 then ⟨code i,bd i ht⟩ else ⟨0,by omega⟩
  have inj (i j : Nat) (hi : i < m+2) (hj : j < m+2) (eq : g i = g j) : i=j := by
    have d : code i = code j := by simpa [g,hi,hj] using congrArg Fin.val eq
    by_cases a : i<j
    · exact (distinct i j a hj d).elim
    by_cases b : j<i
    · exact (distinct j i b hi d.symm).elim
    omega
  have u := pigeon (N:=N-2*m+spare m t) ⟨Fin.val,Fin.isLt,fun _ _ eq => Fin.ext eq⟩ g inj
  omega

theorem circumference (h : Packing N m t x) (hm : 1 ≤ m) (hN : 3 ≤ N) :
    3*m+2 ≤ N + spare m t := by
  by_cases simple : m=1 ∧ 3 ≤ t
  · unfold spare; grind
  have ht : m=1 → t ≤ 2 := by omega
  have choice (e) (he : m ≤ e) (he' : e ≤ m+1)
      (hd : x (m-1) = x e → x m = x (m+1)) : 3*m+2 ≤ N + spare m t := by
    apply boundArc h hm e he he' _ hd ht
    intro z
    have s := h.start
    have v := h.same 0 e (by omega) he' (by omega)
    unfold stamp at v
    have e0 : m-1 = 0 := by omega
    have d := hd (by rw [e0]; omega)
    have tri := h.triple (by
      rw [e0]
      rcases show e=m ∨ e=m+1 by omega with u|u <;> rw [u] at z <;> omega) d
    omega
  by_cases a : x (m-1) = x m
  · exact choice (m+1) (by omega) (by omega) (fun b => a.symm.trans b)
  exact choice m (by omega) (by omega) (fun e => (a e).elim)

def roll (N o i : Nat) := if o ≤ i then i-o else i+N-o

theorem rotate (o i j : Nat) (a b : Nat) (ho : o<N) (hi : i<N) (hj : j<N)
    (h : spread N i j a b) :
    spread N (roll N o i) (roll N o j) a b := by
  unfold spread gap at *
  unfold roll
  split <;> split <;> omega

variable {W : Type} [DecidableEq W] (H : W → W → Prop) [DecidableRel H]
structure Kind (t : Nat) : Prop where
  small : t ≤ 3
  pair : ∀ a b : W, a ≠ b → 1 ≤ t
  nonedge : ∀ a b, a ≠ b → ¬ H a b → 2 ≤ t
  fork : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → ¬ H a b → ¬ H a c → 3 ≤ t

def dist (n : Nat) (cyc : Bool) (u v : Fin n × W) :=
  if u.1 = v.1 then if u.2 = v.2 then 0 else if H u.2 v.2 then 1 else 2
  else if cyc then min (gap u.1.val v.1.val) (n-gap u.1.val v.1.val)
  else gap u.1.val v.1.val

def perim (n m : Nat) (cyc : Bool) := if cyc then n else n+m

variable {n : Nat} {cyc : Bool}
theorem packed (hK : Kind H t) (f : Nat → Fin n × W)
    (w : Witness (dist H n cyc) (m+2) f) (hm : 1 ≤ m) :
    Packing (perim n m cyc) m t
      (fun i => roll (perim n m cyc) (f 0).1.val (f i).1.val) := by
  let N := perim n m cyc
  let x := fun i => (f i).1.val
  let y := fun i => roll N (x 0) (x i)
  have nl : n ≤ N := by unfold N perim; split <;> omega
  have bd (i) : x i < n := (f i).1.isLt
  have eq (i j) : y i = y j ↔ (f i).1 = (f j).1 := by
    rw [← Fin.val_inj]
    change roll N (x 0) (x i) = roll N (x 0) (x j) ↔ x i = x j
    have := bd i
    have := bd j
    have := bd 0
    unfold roll
    split <;> split <;> omega
  have diff (i j) (ij : i<j) (hj : j≤m+1) (e : y i ≠ y j) :
      spread N (y i) (y j) (stamp m i) (stamp m j) := by
    apply rotate (x 0) (x i) (x j) _ _ (by have := bd 0; omega)
      (by have := bd i; omega) (by have := bd j; omega)
    have u := w i j ij (by omega)
    rw [dist,ite_eq_right (mt (eq i j).mpr e)] at u
    unfold x N spread stamp gap perim
    unfold gap at u
    cases cyc <;> simp at u ⊢ <;> omega
  have co (i j) (ij : i<j) (hj : j≤m+1) (e : y i = y j) :
      (f i).2 ≠ (f j).2 ∧ (stamp m i ≠ stamp m j → ¬ H (f i).2 (f j).2) ∧
      stamp m j ≤ stamp m i + 1 := by
    have u := w i j ij (by omega)
    rw [dist,ite_eq_left ((eq i j).mp e)] at u
    unfold stamp
    split at u
    · omega
    split at u <;> grind
  change Packing N m t y
  constructor
  · simp [y,roll]
  · intro i _
    have := bd i
    have := bd 0
    unfold y roll
    split <;> omega
  · intro i j hi hj ne
    by_cases a : i<j
    · exact diff i j a hj ne
    have b : j<i := by have q : i ≠ j := fun a => ne (congrArg y a); omega
    have u := diff j i b hi (Ne.symm ne)
    unfold spread gap at *
    omega
  · intro i j ij hj e
    obtain ⟨a,b,c⟩ := co i j ij hj e
    refine ⟨hK.pair _ _ a, ?_, c⟩
    by_cases d : stamp m i = stamp m j
    · exact Or.inl d.symm
    exact Or.inr (hK.nonedge _ _ a (b d))
  · intro a b
    have u := co (m-1) m (by omega) (by omega) a
    have v := co (m-1) (m+1) (by omega) (by omega) (a.trans b)
    have z := co m (m+1) (by omega) (by omega) b
    exact hK.fork _ _ _ u.1 v.1 z.1 (u.2.1 (by unfold stamp; omega)) (v.2.1 (by unfold stamp; omega))

def result (n t : Nat) (cyc : Bool) :=
  if cyc then (n+4+t)/3 - (if n=3 ∧ t=2 ∨ n=5 ∧ t=3 then 1 else 0)
  else (n+2+t)/2 - (if n=2 ∧ t=2 ∨ n=3 ∧ t=3 then 1 else 0)

theorem upper (hK : Kind H t) (hn : 2 ≤ n) (hc : cyc=true → 3 ≤ n) :
    Upper (dist H n cyc) (result n t cyc) := by
  intro q f h
  have tk := hK.small
  by_cases tiny : q ≤ 2
  · unfold result; cases cyc <;> simp_all <;> grind
  let m := q-2
  have pos : 1 ≤ m := by unfold m; omega
  have w : Witness (dist H n cyc) (m+2) f := by rwa [show m+2=q by unfold m; omega]
  have z := circumference (packed H hK f w pos) pos (by unfold perim; split <;> grind)
  have qeq : q=m+2 := by unfold m; omega
  unfold perim spare at z
  unfold result
  cases cyc <;> simp only [Bool.false_eq_true, ↓reduceIte] at * <;> grind
#print axioms upper
end Arcs
