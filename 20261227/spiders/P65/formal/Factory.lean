import Table
namespace Cooling65.Packing

-- Unreserved ranks in increasing order; at most two discontinuities
-- (the two terminal arms). The three run starts are 0, cut1 and cut2.
structure Track where
  n : Nat
  rank : Nat → Nat
  cut1 : Nat
  cut2 : Nat
  ordered : cut1≤cut2 ∧ cut2≤n
  positive : ∀ i, i<n → 0<rank i
  strict : ∀ i j, i<j → j<n → rank i<rank j
  unit : ∀ i, i+1<n → i+1≠cut1 → i+1≠cut2 → rank (i+1)=rank i+1

def gapPart (T : Track) (lo hi : Nat) : Gap :=
  if lo<hi then ⟨T.rank lo-1,T.rank (hi-1)⟩ else ⟨0,0⟩

def three (T : Track) (lo hi i : Nat) : Gap :=
  if i=0 then gapPart T lo (min hi T.cut1)
  else if i=1 then gapPart T (max lo T.cut1) (min hi T.cut2)
  else gapPart T (max lo T.cut2) hi

def ends (L R : Track) (p q : Pos) (z : Fin 6) : Gap :=
  if z.val<3 then three L p.1 q.1 z.val else three R p.2 q.2 (z.val-3)

def Block (T : Track) (i j : Nat) : Prop :=
  i<j ∧ j≤T.n ∧ T.rank (j-1)+1=T.rank i+(j-i)
instance (T : Track) (i j : Nat) : Decidable (Block T i j) := by
  unfold Block; infer_instance

def seg (T : Track) (i j : Nat) : Seg := ⟨T.rank i-1,j-i⟩
def lastPos (L R : Track) : Pos := (L.n+1,R.n+1)
def tailJob (L R : Track) (p : Pos) : Group := ⟨ends L R p (L.n,R.n),0⟩
def splitJob (L R : Track) (e : Nat) (p x y : Pos) : Group :=
  ⟨ends L R p x,price e ⟨seg L x.1 y.1,seg R x.2 y.2⟩⟩

def Limits (N : Nat) (z : Group) (q : Pos) :=
  Small N z ∧ q.1≤N ∧ q.2≤N ∧ ∀ i, (z.gap i).low ≤ (z.gap i).high
instance (N : Nat) (z : Group) (q : Pos) : Decidable (Limits N z q) := by
  unfold Limits Small; infer_instance

def ValidChoice (L R : Track) (p x y : Pos) :=
  p.1≤x.1 ∧ p.2≤x.2 ∧ Block L x.1 y.1 ∧ Block R x.2 y.2
instance (L R : Track) (p x y : Pos) : Decidable (ValidChoice L R p x y) := by
  unfold ValidChoice; infer_instance

def option (L R : Track) (e N : Nat) (p x y : Pos) : Option (Group × Pos) :=
  if x=(0,0) ∧ y=(0,0) then
    if p.1≤L.n ∧ p.2≤R.n ∧ Limits N (tailJob L R p) (lastPos L R)
    then some (tailJob L R p,lastPos L R) else none
  else
    if ValidChoice L R p x y ∧ Limits N (splitJob L R e p x y) y
    then some (splitJob L R e p x y,y) else none

def choices (L R : Track) (e N : Nat) (p : Pos) :=
  (List.range ((N+1)^4)).filterMap (fun v => option L R e N p
    (digit N 0 v,digit N 1 v) (digit N 2 v,digit N 3 v))

def factory (L R : Track) (e N : Nat) : Factory :=
  ⟨choices L R e N,fun p => decide (p=lastPos L R)⟩

variable {L R : Track} {e N : Nat} {p x y : Pos} {z : Group}

theorem available (hx : x.1≤N ∧ x.2≤N) (hy : y.1≤N ∧ y.2≤N)
    (eq : option L R e N p x y=some (z,y)) :
    (z,y)∈choices L R e N p := by
  let g : Word N 4 := fun i =>
    if i=0 then ⟨x.1,by omega⟩ else if i=1 then ⟨x.2,by omega⟩
    else if i=2 then ⟨y.1,by omega⟩ else ⟨y.2,by omega⟩
  unfold choices
  apply List.mem_filterMap.mpr
  refine ⟨encode N 4 g,List.mem_range.mpr (encBound _ _ _),?_⟩
  rw [digit_encode _ _ _ _ (by decide),digit_encode _ _ _ _ (by decide),
    digit_encode _ _ _ _ (by decide),digit_encode _ _ _ _ (by decide)]
  exact eq

theorem choose_split (c : ValidChoice L R p x y) (b : Limits N (splitJob L R e p x y) y) :
    (splitJob L R e p x y,y)∈choices L R e N p := by
  have x1 := c.2.2.1.1
  have x2 := c.2.2.2.1
  have y1 := b.2.1
  have y2 := b.2.2.1
  have ny : y≠(0,0) := by intro eq; rw [eq] at x1; simp at x1
  apply available (x:=x) (by omega) ⟨y1,y2⟩
  simp [option,ny,c,b]

theorem choose_tail (a : p.1≤L.n) (b : p.2≤R.n)
    (h : Limits N (tailJob L R p) (lastPos L R)) (e : Nat) :
    (tailJob L R p,lastPos L R)∈choices L R e N p := by
  unfold choices
  apply List.mem_filterMap.mpr
  refine ⟨0,List.mem_range.mpr (Nat.pow_pos (by omega)),?_⟩
  simp [digit,option,a,b,h]

theorem optionBounds {q : Pos} (mem : (z,q) ∈ (factory L R e N).options p) :
    Limits N z q ∧
      ((p.1≤L.n ∧ p.2≤R.n ∧ z=tailJob L R p ∧ q=lastPos L R) ∨
        ∃ x, ValidChoice L R p x q ∧ z=splitJob L R e p x q) := by
  change (z,q)∈choices L R e N p at mem
  obtain ⟨v,_,eq⟩ := List.mem_filterMap.mp mem
  unfold option at eq
  split at eq <;> split at eq
  · next h a =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    exact ⟨a.2.2,Or.inl ⟨a.1,a.2.1,rfl,rfl⟩⟩
  · contradiction
  · next h a =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    exact ⟨a.2,Or.inr ⟨_,a.1,rfl⟩⟩
  contradiction

theorem factoryBound (L R : Track) (e N : Nat) : BoundedFactory N (factory L R e N) := by
  intro p _ _
  constructor
  · unfold factory; dsimp only
    unfold choices
    exact Nat.le_trans (List.length_filterMap_le _ _) (Nat.le_of_eq (List.length_range))
  intro z q mem
  have a := (optionBounds mem).1
  exact ⟨a.1,a.2.1,a.2.2.1⟩

theorem traceRegular {G : Store} {r k : Nat} (t : Trace (factory L R e N) G r k p)
    (j : Nat) (lo : k≤j) (hi : j<r) :
    ∀ i, ((G j).gap i).low ≤ ((G j).gap i).high := by
  induction t with
  | finish _ => omega
  | @load p q k kr mem _ ih =>
    by_cases same : k=j
    · subst j; exact (optionBounds mem).1.2.2.2
    exact ih (by omega)

def solve (L R : Track) (e r N : Nat) (xs : List Nat) :=
  bottomUp (factory L R e N) e r N (0,0) xs

theorem solve_iff (L R : Track) (e r N : Nat) (xs : List Nat) (cap : r+xs.length+1≤N) :
    solve L R e r N xs=true ↔
      ∃ G, Trace (factory L R e N) G r 0 (0,0) ∧ ∃ ys,
        ys.map Ticket.length=xs ∧ assignedOrder r 0 ys ∧ Fits e r G ys := by
  apply bottomUp_iff e (factoryBound L R e N) cap (Nat.zero_le _) (Nat.zero_le _)
  intro G t j jr
  exact traceRegular t j (Nat.zero_le _) jr

#print axioms solve_iff
end Cooling65.Packing

