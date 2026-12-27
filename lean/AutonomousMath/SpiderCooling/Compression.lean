import Std

/-! The upper bound for cooling under lexicographic substitution.
All time indices start at zero.  Witnesses of length q use time q-2 twice:
the last vertex is still warm at the end of that round. -/

namespace Cooling63

structure Space (V : Type) where
  d : V → V → Nat
  self : ∀ v, d v v = 0
  sym : ∀ x y, d x y = d y x
  sep : ∀ x y, x ≠ y → 1 ≤ d x y
  tri : ∀ x y z, d x z ≤ d x y + d y z
  cut : ∀ P : V → Prop, (∃ x, P x) → (∃ y, ¬ P y) →
    ∃ x y, P x ∧ ¬ P y ∧ d x y = 1
  neighbor : ∀ x, ∃ y, d x y = 1

variable {V W : Type}
def TriangleFree (G : Space V) : Prop :=
  ∀ x u y, x ≠ y → G.d x u = 1 → G.d u y = 1 → 2 ≤ G.d x y

def Witness (d : V → V → Nat) (q : Nat) (f : Nat → V) : Prop :=
  ∀ i j, i < j → j < q → min j (q-2) < i + d (f i) (f j)

def Upper (d : V → V → Nat) (n : Nat) : Prop :=
  ∀ q f, Witness d q f → q ≤ n

def Attains (d : V → V → Nat) (n : Nat) : Prop :=
  ∃ f, Witness d n f

def Exact (d : V → V → Nat) (n : Nat) : Prop :=
  Upper d n ∧ Attains d n

variable (G : Space V)

def Relax (m k : Nat) (f : Nat → V) : Prop :=
  ∀ i j, i < j → j < m → j < i + G.d (f i) (f j) ∨
    (k ≤ i ∧ j = i+1 ∧ f i = f j)

def Place (m k r : Nat) (f : Nat → V) (t : Nat) (x : V) : Prop :=
  (∀ i, i ≤ k → t < i + G.d (f i) x) ∧
  (∀ j, r ≤ j → j < m → j ≤ t + G.d x (f j))

-- A cut at the left wave front. The witness i remembers a tight inequality.
theorem leftWave {m k r : Nat} {f : Nat → V}
    (h : Relax G m k f) (gap : k+3 ≤ r) (rlt : r < m) :
    ∃ x, Place G m k r f (k+1) x ∧ ∃ i, i ≤ k ∧ i + G.d (f i) x = k+2 := by
  let P := fun z => ∃ i, i ≤ k ∧ i + G.d (f i) z ≤ k+1
  have lo : P (f k) := ⟨k,Nat.le_refl _,by rw [G.self]; omega⟩
  have hi : ¬ P (f r) := by
    rintro ⟨i,ik,hi⟩
    rcases h i r (by omega) rlt with a | ⟨_,b,_⟩ <;> omega
  obtain ⟨z,x,⟨i,ik,li⟩,nx,zx⟩ := G.cut P ⟨_,lo⟩ ⟨_,hi⟩
  have far (a : Nat) (ak : a ≤ k) : k+1 < a + G.d (f a) x := by
    exact Nat.lt_of_not_ge (fun e => nx ⟨a,ak,e⟩)
  have eq : i + G.d (f i) x = k+2 := by
    have := G.tri (f i) z x
    have := far i ik
    omega
  refine ⟨x, ⟨far, ?_⟩, i, ik, eq⟩
  intro j rj jm
  have := G.tri (f i) x (f j)
  rcases h i j (by omega) jm with a | ⟨_,b,_⟩ <;> omega

theorem rightWave {m k r : Nat} {f : Nat → V}
    (h : Relax G m k f) (gap : k+4 ≤ r) (rlt : r < m) :
    ∃ y, Place G m k r f (k+2) y ∧
      ∃ j, r ≤ j ∧ j < m ∧ j = k+2 + G.d y (f j) := by
  let P := fun z => ∃ j, r ≤ j ∧ j < m ∧ k+2 + G.d z (f j) < j
  have lo : P (f r) := ⟨r,Nat.le_refl _,rlt,by rw [G.self]; omega⟩
  have hi : ¬ P (f k) := by
    rintro ⟨j,rj,jm,hi⟩
    rcases h k j (by omega) jm with a | ⟨_,b,_⟩ <;> omega
  obtain ⟨z,y,⟨j,rj,jm,lj⟩,ny,zy⟩ := G.cut P ⟨_,lo⟩ ⟨_,hi⟩
  have far (a : Nat) (ra : r ≤ a) (am : a < m) : a ≤ k+2 + G.d y (f a) :=
    Nat.le_of_not_gt (fun e => ny ⟨a,ra,am,e⟩)
  have eq : j = k+2 + G.d y (f j) := by
    have := G.tri y z (f j)
    have := G.sym z y
    have := far j rj jm
    omega
  refine ⟨y, ⟨?_, far⟩, j, rj, jm, eq⟩
  intro i ik
  have := G.tri (f i) y (f j)
  rcases h i j (by omega) jm with a | ⟨_,b,_⟩ <;> omega

theorem doubleGap {m k : Nat} {f : Nat → V}
    (tf : TriangleFree G) (h : Relax G m k f) (rlt : k+4 < m) :
    ∃ x y, Place G m k (k+4) f (k+1) x ∧ Place G m k (k+4) f (k+2) y ∧
              2 ≤ G.d x y := by
  obtain ⟨x,px,i,ik,li⟩ := leftWave G h (by omega) rlt
  obtain ⟨y,py,j,rj,jm,lj⟩ := rightWave G h (by omega) rlt
  let u := f (k+2)
  have lu (a : Nat) (ak : a ≤ k) : k+2 < a + G.d (f a) u := by
    unfold u
    rcases h a (k+2) (by omega) (by omega) with v | ⟨_,w,_⟩ <;> omega
  have ru (a : Nat) (ra : k+4 ≤ a) (am : a < m) : a ≤ k+1 + G.d u (f a) := by
    unfold u
    rcases h (k+2) a (by omega) am with v | ⟨_,w,_⟩ <;> omega
  have xu : x ≠ u := by intro e; rw [e] at li; have := lu i ik; omega
  have uy : u ≠ y := by intro e; rw [← e] at lj; have := ru j rj jm; omega
  have xy : x ≠ y := by intro e; rw [e] at li; have := py.1 i ik; omega
  by_cases a : 2 ≤ G.d x u
  · exact ⟨x,u,px,⟨lu,by intro z za az; have := ru z za az; omega⟩,a⟩
  by_cases b : 2 ≤ G.d u y
  · exact ⟨u,y,⟨fun z zk => Nat.lt_of_succ_lt (lu z zk),ru⟩,py,b⟩
  have := G.sep _ _ xu
  have := G.sep _ _ uy
  exact ⟨x,y,px,py,tf x u y xy (by omega) (by omega)⟩

-- Compress the first four unprocessed times, independently of where
-- the doubles occur. If a fifth time exists it remains unprocessed.
theorem compress {m k : Nat} {f : Nat → V} (tf : TriangleFree G)
    (h : Relax G m k f) (room : k+4 ≤ m) : ∃ g, Relax G (m-1) (k+3) g := by
  by_cases last : m = k+4
  · obtain ⟨x,px,_⟩ := leftWave (r:=k+3) G h (by omega) (by omega)
    let g := fun i => if i ≤ k then f i else if i = k+1 then x else f (k+3)
    refine ⟨g, ?_⟩
    intro i j ij jm
    left
    by_cases jk : j ≤ k
    · simp only [g, ite_eq_left jk, ite_eq_left (show i ≤ k by omega)]
      rcases h i j ij (by omega) with a | ⟨b,_⟩ <;> omega
    by_cases ik : i ≤ k
    · simp only [g, ite_eq_left ik, ite_eq_right jk]
      split
      · subst j; exact px.1 i ik
      · rcases h i (k+3) (by omega) (by omega) with a | ⟨_,b,_⟩ <;> omega
    simp only [g, ite_eq_right ik, ite_eq_right jk, ite_eq_left (show i = k+1 by omega),
      ite_eq_right (show j ≠ k+1 by omega)]
    have := px.2 (k+3) (by omega) (by omega)
    omega
  obtain ⟨x,y,px,py,dxy⟩ := doubleGap G tf h (by omega)
  let g := fun i => if i ≤ k then f i else if i = k+1 then x else
    if i = k+2 then y else f (i+1)
  refine ⟨g, ?_⟩
  intro i j ij jm
  by_cases ik : k+3 ≤ i
  · have eq (a : Nat) (ha : k+3 ≤ a) : g a = f (a+1) := by
      simp only [g, ite_eq_right (show ¬ a ≤ k by omega), ite_eq_right (show a ≠ k+1 by omega),
        ite_eq_right (show a ≠ k+2 by omega)]
    rw [eq i ik, eq j (by omega)]
    rcases h (i+1) (j+1) (by omega) (by omega) with a | ⟨_,b,c⟩
    · left; omega
    · exact Or.inr ⟨ik,by omega,c⟩
  left
  have prefixEq (a : Nat) (ak : a ≤ k) : g a = f a := by simp only [g, ite_eq_left ak]
  have xeq : g (k+1) = x := by simp [g]; omega
  have yeq : g (k+2) = y := by simp [g]; omega
  by_cases jk : j ≤ k
  · rw [prefixEq i (by omega), prefixEq j jk]
    rcases h i j ij (by omega) with a | ⟨b,_⟩ <;> omega
  by_cases jx : j = k+1
  · subst j; rw [xeq, prefixEq i (by omega)]; exact px.1 _ (by omega)
  by_cases jy : j = k+2
  · subst j; rw [yeq]
    by_cases ix : i = k+1
    · subst i; rw [xeq]; omega
    rw [prefixEq i (by omega)]
    exact py.1 _ (by omega)
  have ej : g j = f (j+1) := by simp only [g, ite_eq_right jk, ite_eq_right jx, ite_eq_right jy]
  rw [ej]
  by_cases ix : i = k+1
  · subst i; rw [xeq]
    have := px.2 (j+1) (by omega) (by omega)
    omega
  by_cases iy : i = k+2
  · subst i; rw [yeq]
    have := py.2 (j+1) (by omega) (by omega)
    omega
  rw [prefixEq i (by omega)]
  rcases h i (j+1) (by omega) (by omega) with a | ⟨_,b,_⟩ <;> omega

-- The remaining at most three times. Preserve the last old vertex
-- as the last manual choice, and leave a neighbour warm.
theorem tail {m k : Nat} {f : Nat → V} (h : Relax G m k f)
    (short : m ≤ k+3) : Attains G.d m := by
  by_cases tiny : m < 2
  · exact ⟨f, by intro i j ij jm; omega⟩
  obtain ⟨z,wz⟩ := G.neighbor (f (m-1))
  let g := fun i => if i < m-2 then f i else if i = m-2 then f (m-1) else z
  refine ⟨g, ?_⟩
  intro i j ij jm
  by_cases early : j < m-2
  · simp only [g, ite_eq_left early, ite_eq_left (show i < m-2 by omega)]
    rcases h i j ij jm with a | ⟨b,c,_⟩ <;> omega
  by_cases ei : i < m-2
  · have d : m-1 < i + G.d (f i) (f (m-1)) := by
      rcases h i (m-1) (by omega) (by omega) with a | ⟨_,b,_⟩ <;> omega
    simp only [g, ite_eq_left ei, ite_eq_right early]
    have := G.tri (f i) z (f (m-1))
    have := G.sym z (f (m-1))
    split <;> omega
  simp only [g, ite_eq_right ei, ite_eq_left (show i = m-2 by omega),
    ite_eq_right early, ite_eq_right (show j ≠ m-2 by omega)]
  omega

theorem convert {n m k : Nat} {f : Nat → V} (tf : TriangleFree G) (up : Upper G.d n)
    (h : Relax G m k f) (km : k ≤ m) : 3*m+k ≤ 4*n := by
  by_cases room : k+4 ≤ m
  · obtain ⟨g, hg⟩ := compress G tf h room
    have := convert tf up hg (by omega)
    omega
  obtain ⟨g,hg⟩ := tail G h (by omega)
  have := up _ _ hg
  omega
termination_by m

-- Distances in a lexicographic product for nontrivial connected base.
-- H is the edge relation in an arbitrary fibre.
def lex [DecidableEq V] [DecidableEq W] (H : W → W → Prop) [DecidableRel H]
    (x y : V × W) : Nat :=
  if x.1 = y.1 then if x.2 = y.2 then 0 else if H x.2 y.2 then 1 else 2
  else G.d x.1 y.1

theorem projected {X : Type} (d : X → X → Nat) (p : X → V) (n : Nat)
    (within : ∀ x y, p x = p y → d x y ≤ 2)
    (between : ∀ x y, p x ≠ p y → d x y ≤ G.d (p x) (p y))
    (tf : TriangleFree G) (up : Upper G.d n) : Upper d (4*n/3+1) := by
  intro q f w
  have h : Relax G (q-1) 0 (fun i => p (f i)) := by
    intro i j ij jm
    have := w i j ij (by omega)
    by_cases same : p (f i) = p (f j)
    · have := within _ _ same
      exact Or.inr ⟨Nat.zero_le _,by omega,same⟩
    · have := between _ _ same
      left
      change j < i + G.d (p (f i)) (p (f j))
      omega
  have := convert G tf up h (Nat.zero_le _)
  omega

theorem lex_upper [DecidableEq V] [DecidableEq W] (H : W → W → Prop) [DecidableRel H]
    (n : Nat) (tf : TriangleFree G) (up : Upper G.d n) :
    Upper (lex G H) (4*n/3+1) := by
  apply projected G _ Prod.fst _ _ _ tf up
  · intro x y e
    unfold lex
    rw [ite_eq_left e]
    split
    · omega
    split <;> omega
  · intro x y e
    simp [lex,e]

#print axioms lex_upper
end Cooling63

