import Init
namespace Sweeps
set_option maxHeartbeats 4000000
structure Net where
  sites : List Nat
  uniq : sites.Nodup
  L : Nat → Nat
  R : Nat → Nat
  left : ∀ i ∈ sites, L i ≠ i
  right : ∀ i ∈ sites, R i ≠ i

abbrev State := Nat → Bool
def bit (a b c : Bool) := if a || !c then !b else b
def step (G : Net) (s : State) (i : Nat) : State :=
  fun j => if j=i then bit (s (G.L i)) (s i) (s (G.R i)) else s j

def Full (G : Net) (w : List Nat) := w.Nodup ∧ ∀ i, i ∈ w ↔ i ∈ G.sites
def Does (G : Net) (n : Nat) (F : State → State) :=
  ∃ W : List (List Nat), W.length = n ∧ (∀ w ∈ W, Full G w) ∧
    ∀ s, W.flatten.foldl (step G) s = F s

variable {G : Net}

theorem twice (i : Nat) (hi : i ∈ G.sites) (s : State) : step G (step G s i) i = s := by
  funext j
  by_cases h : j=i
  · subst j
    simp [step,G.left i hi,G.right i hi,bit]
    split <;> simp_all
  · simp [step,h]

theorem cancel (w : List Nat) (hw : ∀ i ∈ w, i ∈ G.sites) (s : State) :
    w.reverse.foldl (step G) (w.foldl (step G) s) = s := by
  induction w generalizing s with
  | nil => rfl
  | cons i w ih =>
    simp only [List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [ih (fun j h => hw j (by simp [h])),twice i (hw i (by simp))]

theorem seq {n m : Nat} {F H : State → State} (a : Does G n F) (b : Does G m H) :
    Does G (n+m) (fun s => H (F s)) := by
  obtain ⟨u,hu,au,bu⟩ := a
  obtain ⟨v,hv,av,bv⟩ := b
  refine ⟨u++v,by simp [hu,hv],?_,?_⟩
  · intro w hw
    rcases List.mem_append.mp hw with h|h
    · exact au _ h
    · exact av _ h
  · intro s; simp [List.flatten_append,List.foldl_append,bu,bv]

theorem pair (u v : List Nat) (hu : u.Nodup) (hv : v.Nodup)
    (same : ∀ i, i ∈ u ↔ i ∈ v) (sub : ∀ i ∈ u, i ∈ G.sites) :
    Does G 2 (fun s => (u++v).foldl (step G) s) := by
  let w := G.sites.filter (fun i => !u.contains i)
  have mem (i) : i ∈ w ↔ i ∈ G.sites ∧ i ∉ u := by simp [w]
  have nd : w.Nodup := G.uniq.filter _
  refine ⟨[u++w,w.reverse++v],rfl,?_,?_⟩
  · intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · refine ⟨List.nodup_append.mpr ⟨hu,nd,?_⟩,?_⟩
      · intro a ha b hb eq; subst b; exact (mem a|>.mp hb).2 ha
      · intro i; rw [List.mem_append,mem]; specialize sub i; grind
    · have nr := (List.reverse_perm w).symm.nodup nd
      refine ⟨List.nodup_append.mpr ⟨nr,hv,?_⟩,?_⟩
      · intro a ha b hb eq; subst b
        exact ((mem a).mp (List.mem_reverse.mp ha)).2 ((same a).mpr hb)
      · intro i; rw [List.mem_append,List.mem_reverse,mem,← same]; specialize sub i; grind
  · intro s
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil,List.foldl_append]
    rw [cancel w (fun i h => ((mem i).mp h).1)]

structure Win (G : Net) where
  a : Nat
  b : Nat
  c : Nat
  ma : a ∈ G.sites
  mb : b ∈ G.sites
  mc : c ∈ G.sites
  ab : a ≠ b
  bc : b ≠ c
  ac : a ≠ c
  ra : G.R a = b
  lb : G.L b = a
  rb : G.R b = c
  lc : G.L c = b
  la : G.L a ≠ b
  la' : G.L a ≠ c
  rc : G.R c ≠ a
  rc' : G.R c ≠ b

abbrev Triple := Bool × Bool × Bool
variable (w : Win G)

def put (s : State) (t : Triple) : State :=
  fun j => if j=w.a then t.1 else if j=w.b then t.2.1 else if j=w.c then t.2.2 else s j

def get (s : State) : Triple := (s w.a,s w.b,s w.c)
def toggle (i : Nat) (s : State) : State := fun j => if j=i then !s i else s j
def controlled (i k : Nat) (s : State) : State := fun j => if j=i ∧ s k then !s i else s j

inductive Op | A | B | C | nA | cx
open Op
def eval (l r : Bool) (t : Triple) : Op → Triple
  | A => (bit l t.1 t.2.1,t.2)
  | B => (t.1,bit t.1 t.2.1 t.2.2,t.2.2)
  | C => (t.1,t.2.1,bit t.2.1 t.2.2 r)
  | nA => (!t.1,t.2)
  | cx => (if t.2.1 then !t.1 else t.1,t.2)
def act (s : State) : Op → State
  | A => step G s w.a
  | B => step G s w.b
  | C => step G s w.c
  | nA => toggle w.a s
  | cx => controlled w.a w.b s

theorem localStep (s : State) (t : Triple) (o : Op) :
    act w (put w s t) o = put w s (eval (s (G.L w.a)) (s (G.R w.c)) t o) := by
  funext j
  have ab := w.ab
  have bc := w.bc
  have ac := w.ac
  cases o <;> simp [act,eval,step,put,toggle,controlled,G.left w.a w.ma,
    G.right w.c w.mc,w.la,w.la',w.rc,w.rc',w.ra,w.lb,w.rb,w.lc,
    Ne.symm ab,Ne.symm bc,Ne.symm ac] <;> grind

theorem localRun (s : State) (os : List Op) :
    os.foldl (act w) s = put w s (os.foldl (eval (s (G.L w.a)) (s (G.R w.c))) (get w s)) := by
  have aux (t : Triple) :
      os.foldl (act w) (put w s t) = put w s (os.foldl (eval (s (G.L w.a)) (s (G.R w.c))) t) := by
    induction os generalizing t with
    | nil => rfl
    | cons o os ih => simp only [List.foldl_cons,localStep,ih]
  have h : put w s (get w s) = s := by funext i; simp [put,get]; grind
  exact (congrArg (fun v => os.foldl (act w) v) h.symm).trans (aux _)

def Realizes (n : Nat) (os : List Op) := Does G n (fun s => os.foldl (act w) s)

theorem chain {n m : Nat} {u v : List Op} (h : Realizes w n u) (g : Realizes w m v) :
    Realizes w (n+m) (u++v) := by
  unfold Realizes at *
  simp only [List.foldl_append]
  exact seq h g

theorem word2121 : Realizes w 2 [B,A,B,A] := by
  have ma := w.ma
  have mb := w.mb
  have mc := w.mc
  have ab := w.ab
  have bc := w.bc
  have ac := w.ac
  exact pair [w.b,w.a] [w.b,w.a] (by simp <;> grind) (by simp <;> grind)
    (by simp <;> grind) (by simp <;> grind)

theorem word3232 : Realizes w 2 [C,B,C,B] := by
  have ma := w.ma
  have mb := w.mb
  have mc := w.mc
  have ab := w.ab
  have bc := w.bc
  have ac := w.ac
  exact pair [w.c,w.b] [w.c,w.b] (by simp <;> grind) (by simp <;> grind)
    (by simp <;> grind) (by simp <;> grind)

theorem word312123 : Realizes w 2 [C,A,B,A,B,C] := by
  have ma := w.ma
  have mb := w.mb
  have mc := w.mc
  have ab := w.ab
  have bc := w.bc
  have ac := w.ac
  exact pair [w.c,w.a,w.b] [w.a,w.b,w.c] (by simp <;> grind) (by simp <;> grind)
    (by simp <;> grind) (by simp <;> grind)

theorem word123231 : Realizes w 2 [A,B,C,B,C,A] := by
  have ma := w.ma
  have mb := w.mb
  have mc := w.mc
  have ab := w.ab
  have bc := w.bc
  have ac := w.ac
  exact pair [w.a,w.b,w.c] [w.b,w.c,w.a] (by simp <;> grind) (by simp <;> grind)
    (by simp <;> grind) (by simp <;> grind)

theorem word321213 : Realizes w 2 [C,B,A,B,A,C] := by
  have ma := w.ma
  have mb := w.mb
  have mc := w.mc
  have ab := w.ab
  have bc := w.bc
  have ac := w.ac
  exact pair [w.c,w.b,w.a] [w.b,w.a,w.c] (by simp <;> grind) (by simp <;> grind)
    (by simp <;> grind) (by simp <;> grind)

theorem word132321 : Realizes w 2 [A,C,B,C,B,A] := by
  have ma := w.ma
  have mb := w.mb
  have mc := w.mc
  have ab := w.ab
  have bc := w.bc
  have ac := w.ac
  exact pair [w.a,w.c,w.b] [w.c,w.b,w.a] (by simp <;> grind) (by simp <;> grind)
    (by simp <;> grind) (by simp <;> grind)

theorem word2323 : Realizes w 2 [B,C,B,C] := by
  have ma := w.ma
  have mb := w.mb
  have mc := w.mc
  have ab := w.ab
  have bc := w.bc
  have ac := w.ac
  exact pair [w.b,w.c] [w.b,w.c] (by simp <;> grind) (by simp <;> grind)
    (by simp <;> grind) (by simp <;> grind)

theorem word1212 : Realizes w 2 [A,B,A,B] := by
  have ma := w.ma
  have mb := w.mb
  have mc := w.mc
  have ab := w.ab
  have bc := w.bc
  have ac := w.ac
  exact pair [w.a,w.b] [w.a,w.b] (by simp <;> grind) (by simp <;> grind)
    (by simp <;> grind) (by simp <;> grind)

def neg : List Op := [B,A,B,A,C,B,C,B,C,A,B,A,B,C,A,B,C,B,C,A,C,B,A,B,A,C,C,B,A,B,A,C,B,A,B,A,C,A,B,A,B,C,A,B,C,B,C,A,C,B,C,B,A,C,B,C,B,A,A,C,B,C,B,A,B,A,B,A,C,B,A,B,A,C]
theorem negRun  : Realizes w 28 neg :=
  (chain w (chain w (chain w (chain w (chain w (chain w (chain w (chain w (chain w (chain w (chain w (chain w (chain w (word2121 w) (word3232 w)) (word312123 w)) (word123231 w)) (word321213 w)) (word321213 w)) (word2121 w)) (word312123 w)) (word123231 w)) (word3232 w)) (word132321 w)) (word132321 w)) (word2121 w)) (word321213 w))

def xorR : List Op := [B,A,B,A,nA,C,B,C,B,A,C,B,C,B,A,C,A,B,A,B,C,nA,C,A,B,A,B,C,B,C,B,C,A,B,C,B,C,A]
theorem xorRRun (f : Realizes w 28 [nA]) : Realizes w 70 xorR :=
  (chain w (chain w (chain w (chain w (chain w (chain w (chain w (chain w (word2121 w) f) (word3232 w)) (word132321 w)) (word312123 w)) f) (word312123 w)) (word2323 w)) (word123231 w))

def tof : List Op := [A,B,A,B,A,B,A,B,A,B,A,B,cx,A,B,A,B,A,B,A,B,A,B,A,B,cx]
theorem tofRun (x : Realizes w 70 [cx]) : Realizes w 152 tof :=
  (chain w (chain w (chain w (chain w (chain w (chain w (chain w (word1212 w) (word1212 w)) (word1212 w)) x) (word1212 w)) (word1212 w)) (word1212 w)) x)

set_option maxRecDepth 8192
theorem truthN : ∀ l r a b c : Bool,
    neg.foldl (eval l r) (a,b,c) = (a,!b,c) := by decide +kernel

theorem truthC : ∀ l r a b c : Bool,
    xorR.foldl (eval l r) (a,b,c) = (a,if c then !b else b,c) := by decide +kernel

theorem truthT : ∀ l r a b c : Bool,
    tof.foldl (eval l r) (a,b,c) = (if l && c then !a else a,b,c) := by decide +kernel

theorem effect {n : Nat} {os : List Op} (e : Realizes w n os)
    (F : State → State)
    (h : ∀ s, put w s (os.foldl (eval (s (G.L w.a)) (s (G.R w.c))) (get w s)) = F s) :
    Does G n F := by
  have eq : (fun s => os.foldl (act w) s) = F := by
    funext s
    exact (localRun w s os).trans (h s)
  rw [← eq]; exact e

theorem notGate : Does G 28 (toggle w.b) := by
  apply effect w (negRun w)
  intro s
  unfold get
  rw [truthN]
  funext j
  have := w.ab
  simp [put,toggle]; grind

theorem ctrlGate (ha : Does G 28 (toggle w.a)) : Does G 70 (controlled w.b w.c) := by
  apply effect w (xorRRun w ha)
  intro s
  unfold get
  rw [truthC]
  funext j
  have := w.ab
  simp [put,controlled]; grind

def two (i j k : Nat) (s : State) : State :=
  fun t => if t=i ∧ s j ∧ s k then !s i else s t

theorem toffoli (ha : Does G 70 (controlled w.a w.b)) :
    Does G 152 (two w.a (G.L w.a) w.c) := by
  apply effect w (tofRun w ha)
  intro s
  unfold get
  rw [truthT]
  funext j
  simp [put,two]; grind

def prev (n i : Nat) := if i = 0 then n-1 else i-1
def nextSite (n i : Nat) := if i+1=n then 0 else i+1

def ring (n : Nat) (hn : 4 ≤ n) : Net where
  sites := List.range n
  uniq := List.nodup_range
  L := prev n
  R := nextSite n
  left := by simp [prev]; grind
  right := by simp [nextSite]; grind

theorem prev_lt {n i : Nat} (h : i < n) : prev n i < n := by unfold prev; grind
theorem next_prev {n i : Nat} (h : i < n) : nextSite n (prev n i) = i := by
  unfold prev nextSite; grind

def window {n : Nat} (hn : 4 ≤ n) (i : Nat) (hi : i < n) : Win (ring n hn) where
  a := prev n i
  b := i
  c := nextSite n i
  ma := List.mem_range.mpr (prev_lt hi)
  mb := List.mem_range.mpr hi
  mc := List.mem_range.mpr (by unfold nextSite; grind)
  ab := by unfold prev; grind
  bc := by unfold nextSite; grind
  ac := by unfold prev nextSite; grind
  ra := next_prev hi
  lb := rfl
  rb := rfl
  lc := by simp [ring,prev,nextSite]; grind
  la := by simp [ring,prev]; grind
  la' := by simp [ring,prev,nextSite]; grind
  rc := by simp [ring,prev,nextSite]; grind
  rc' := by simp [ring,nextSite]; grind

theorem basicGates {n : Nat} (hn : 4 ≤ n) (i : Nat) (hi : i < n) :
    Does (ring n hn) 28 (toggle i) ∧
    Does (ring n hn) 70 (controlled i (nextSite n i)) ∧
    Does (ring n hn) 152 (two i (prev n i) (nextSite n (nextSite n i))) := by
  have N (j) (hj : j < n) : Does (ring n hn) 28 (toggle j) := notGate (window hn j hj)
  have C (j) (hj : j < n) : Does (ring n hn) 70 (controlled j (nextSite n j)) :=
    ctrlGate (window hn j hj) (N _ (prev_lt hj))
  refine ⟨N i hi,C i hi,?_⟩
  have h : nextSite n i < n := by unfold nextSite; grind
  have e : prev n (nextSite n i) = i := by unfold prev nextSite; grind
  have f := toffoli (window hn _ h)
  change Does (ring n hn) 70 (controlled (prev n (nextSite n i)) (nextSite n i)) →
    Does (ring n hn) 152 (two (prev n (nextSite n i)) (prev n (prev n (nextSite n i)))
      (nextSite n (nextSite n i))) at f
  rw [e] at f
  exact f (C i hi)

#print axioms basicGates
end Sweeps
