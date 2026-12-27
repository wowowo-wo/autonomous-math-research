import Std
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
namespace Patrol
abbrev V := Fin 16
def link (i j : Nat) : Prop :=
  i = j ∨ j < 4 ∨
  (i < 4 ∧ (j-4)%3 = 0 ∧ (i = (j-4)/3 ∨ i = ((j-4)/3+1)%4)) ∨
  (4 ≤ i ∧ j = i+1 ∧ (j-4)%3 ≠ 0)
instance (i j : Nat) : Decidable (link i j) := by unfold link; infer_instance
def step (i j : V) := link (min i.val j.val) (max i.val j.val)
instance (i j : V) : Decidable (step i j) := by unfold step; infer_instance
def family (i : V) : List Nat :=
  #[[55392, 50016, 56064, 7008, 8128, 56384, 40832, 33760, 50112, 40032, 24448, 56704, 8096, 4064, 53120, 7648], [50016, 7008, 56064, 55392, 8000, 64576, 65024, 57952, 58176, 7776, 32512, 64768, 64544, 60512, 61184, 31840], [56064, 7008, 55392, 50016, 64000, 57968, 61552, 4976, 6768, 62208, 63536, 59504, 57712, 25456, 30832, 58160], [56064, 55392, 50016, 7008, 53360, 5104, 39808, 33776, 54144, 39024, 49648, 17392, 7088, 3056, 50096, 6640], [57216, 65280, 56384, 50112, 58176, 8000, 16268, 64652, 59276], [8076, 64524, 58244, 58248], [16271, 64655, 59279], [64608, 63600, 57952, 7776, 64000, 6768, 64537, 58489, 15481], [64521, 57465, 7288, 7281], [64543, 58495, 15487], [58224, 50160, 62208, 4976, 54144, 53360, 57587, 9203, 58259], [57459, 1011, 58241, 58242], [57599, 9215, 58271], [8160, 7152, 40032, 33760, 39808, 39024, 8086, 2038, 7414], [8070, 1014, 7284, 7282], [8095, 2047, 7423]][i.val]!
def dist (i : V) : List Nat :=
  #[[0, 1, 1, 1, 1, 2, 3, 2, 3, 4, 2, 3, 4, 1, 2, 3], [1, 0, 1, 1, 1, 2, 3, 1, 2, 3, 2, 3, 4, 2, 3, 4], [1, 1, 0, 1, 2, 3, 4, 1, 2, 3, 1, 2, 3, 2, 3, 4], [1, 1, 1, 0, 2, 3, 4, 2, 3, 4, 1, 2, 3, 1, 2, 3], [1, 1, 2, 2, 0, 1, 2, 2, 3, 4, 3, 4, 5, 2, 3, 4], [2, 2, 3, 3, 1, 0, 1, 3, 4, 5, 4, 5, 6, 3, 4, 5], [3, 3, 4, 4, 2, 1, 0, 4, 5, 6, 5, 6, 7, 4, 5, 6], [2, 1, 1, 2, 2, 3, 4, 0, 1, 2, 2, 3, 4, 3, 4, 5], [3, 2, 2, 3, 3, 4, 5, 1, 0, 1, 3, 4, 5, 4, 5, 6], [4, 3, 3, 4, 4, 5, 6, 2, 1, 0, 4, 5, 6, 5, 6, 7], [2, 2, 1, 1, 3, 4, 5, 2, 3, 4, 0, 1, 2, 2, 3, 4], [3, 3, 2, 2, 4, 5, 6, 3, 4, 5, 1, 0, 1, 3, 4, 5], [4, 4, 3, 3, 5, 6, 7, 4, 5, 6, 2, 1, 0, 4, 5, 6], [1, 2, 2, 1, 2, 3, 4, 3, 4, 5, 2, 3, 4, 0, 1, 2], [2, 3, 3, 2, 3, 4, 5, 4, 5, 6, 3, 4, 5, 1, 0, 1], [3, 4, 4, 3, 4, 5, 6, 5, 6, 7, 4, 5, 6, 2, 1, 0]][i.val]!


def d (i j : V) := (dist i)[j.val]!
theorem graph : (∀ i j : V, step i j ↔ d i j ≤ 1) ∧
    (∀ i j : V, d i j = 0 ↔ i = j) ∧
    (∀ i j : V, d i j = d j i) ∧
    (∀ i j k : V, step i j → d i k ≤ d j k + 1) ∧
    (∀ i j : V, i ≠ j → ∃ k, step i k ∧ d k j < d i j) ∧
    (∀ i j k : V, j < i → k < i → step i j → step i k → step j k) ∧
    (∀ i j : V, d i j ≤ 7) ∧
    (∀ i j k : V, 7 ≤ d i j → 7 ≤ d i k → d j k < 7) := by decide +kernel

def inside (b : Nat) (x : V) := b.testBit x.val = true
instance (b : Nat) (x : V) : Decidable (inside b x) := by unfold inside; infer_instance
theorem inv : (∀ i : V, ∃ b ∈ family i, ∀ x, inside b x → 1 < d i x) ∧
    (∀ i : V, ∀ b ∈ family i, ∃ x, inside b x) ∧
    (∀ i j : V, step i j → ∀ b ∈ family j, ∃ a ∈ family i,
      ∀ x, inside a x → 1 < d i x ∧ 1 < d j x ∧ ∃ y, step x y ∧ inside b y) := by
  decide +kernel

def Safe (r : Nat) (c : Nat → V) (t : Nat) (x : V) : Nat → Prop
  | 0 => r < d (c t) x
  | n+1 => r < d (c t) x ∧ r < d (c (t+1)) x ∧
    ∃ y, step x y ∧ Safe r c (t+1) y n

theorem mono {r : Nat} {c : Nat → V} {n m : Nat} (h : m ≤ n) (t : Nat) (x : V)
    (s : Safe r c t x n) : Safe r c t x m := by
  induction m generalizing n t x with
  | zero =>
    cases n with
    | zero => exact s
    | succ n => exact s.1
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨a,b,y,e,f⟩ := s
      exact ⟨a,b,y,e,ih (by omega : m ≤ n) _ _ f⟩

theorem compact (P : V → Nat → Prop)
    (dec : ∀ x m n, m ≤ n → P x n → P x m)
    (h : ∀ n, ∃ x, P x n) : ∃ x, ∀ n, P x n := by
  classical
  apply Classical.byContradiction
  intro bad
  have fail : ∀ x, ∃ n, ¬ P x n := fun x => Classical.byContradiction fun hn =>
    bad ⟨x, fun n => Classical.byContradiction fun hx => hn ⟨n,hx⟩⟩
  have aux : ∀ l : List V, ∃ n, ∀ x ∈ l, ¬ P x n := by
    intro l
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons x l ih =>
      obtain ⟨m,hm⟩ := fail x
      obtain ⟨n,hn⟩ := ih
      refine ⟨m+n, ?_⟩
      intro y hy py
      rcases List.mem_cons.mp hy with eq | mem
      · subst y; exact hm (dec x m _ (by omega) py)
      · exact hn y mem (dec y n _ (by omega) py)
  obtain ⟨n,hn⟩ := aux (List.finRange 16)
  obtain ⟨x,hx⟩ := h n
  exact hn x (by simp) hx

def Legal (c : Nat → V) := ∀ t, step (c t) (c (t+1))
def Escape (r : Nat) (c f : Nat → V) := Legal f ∧
  ∀ t, r < d (c t) (f t) ∧ r < d (c (t+1)) (f t)
def Wins (r : Nat) := ∃ c, Legal c ∧ ¬ ∃ f, Escape r c f

theorem lower (c : Nat → V) (hc : Legal c) : ∃ f, Escape 1 c f := by
  classical
  have finite : ∀ n t, ∃ b ∈ family (c t), ∀ x, inside b x → Safe 1 c t x n := by
    intro n
    induction n with
    | zero => intro t; exact inv.1 (c t)
    | succ n ih =>
      intro t
      obtain ⟨b,hb,prev⟩ := ih (t+1)
      obtain ⟨a,ha,next⟩ := inv.2.2 _ _ (hc t) b hb
      refine ⟨a,ha,?_⟩
      intro x hx
      obtain ⟨s,u,y,e,hy⟩ := next x hx
      exact ⟨s,u,y,e,prev y hy⟩
  have start : ∃ x, ∀ n, Safe 1 c 0 x n := by
    apply compact _ (fun x _ _ h => mono h _ x)
    intro n
    obtain ⟨b,hb,f⟩ := finite n 0
    obtain ⟨x,hx⟩ := inv.2.1 _ b hb
    exact ⟨x,f x hx⟩
  let State := fun t => {x : V // ∀ n, Safe 1 c t x n}
  have go (t : Nat) (x : State t) : ∃ y : State (t+1), step x.val y.val := by
    have all : ∀ n, ∃ y, step x.val y ∧ Safe 1 c (t+1) y n :=
      fun n => (x.property (n+1)).2.2
    obtain ⟨y,hy⟩ := compact (fun y n => step x.val y ∧ Safe 1 c (t+1) y n)
      (fun _ _ _ h s => ⟨s.1,mono h _ _ s.2⟩) all
    exact ⟨⟨y,fun n => (hy n).2⟩,(hy 0).1⟩
  let walk : ∀ t, State t := Nat.rec (motive := State)
    ⟨start.choose,start.choose_spec⟩ (fun t x => (go t x).choose)
  exact ⟨fun t => (walk t).val, fun t => (go t (walk t)).choose_spec,
    fun t => ⟨((walk t).property 1).1, ((walk t).property 1).2.1⟩⟩

def route (t : Nat) : V := (#[4,1,7,2,10,3,13] : Array V)[t]?.getD 13
theorem legalRoute : Legal route := by
  have small : ∀ t : Fin 7, step (route t.val) (route (t.val+1)) := by decide +kernel
  intro t
  by_cases h : t < 7
  · exact small ⟨t,h⟩
  · have big (n : Nat) (a : 7 ≤ n) : route n = 13 := by
      simp [route, Array.getElem?_eq_none (by simpa using a : (#[4,1,7,2,10,3,13] : Array V).size ≤ n)]
    rw [big t (by omega),big (t+1) (by omega)]
    decide

def run (t : Nat) (x : V) : Nat → Bool
  | 0 => decide (2 < d (route t) x)
  | n+1 => decide (2 < d (route t) x ∧ 2 < d (route (t+1)) x) &&
    (List.finRange 16).any fun y => decide (step x y) && run (t+1) y n

theorem upper : Wins 2 := by
  have check : ∀ x, run 0 x 6 = false := by decide +kernel
  refine ⟨route,legalRoute,?_⟩
  rintro ⟨f,hf,hs⟩
  have ok : ∀ n t, run t (f t) n = true := by
    intro n
    induction n with
    | zero => intro t; simpa [run] using (hs t).1
    | succ n ih =>
      intro t
      rw [run, Bool.and_eq_true,List.any_eq_true]
      exact ⟨decide_eq_true (hs t), f (t+1), by simp,
        by simp [hf t, ih _]⟩
  exact Bool.noConfusion ((ok 6 0).symm.trans (check _))

theorem radius : Wins 2 ∧ ∀ r, r < 2 → ¬ Wins r := by
  refine ⟨upper,?_⟩
  rintro r hr ⟨c,hc,no⟩
  obtain ⟨f,hf,hs⟩ := lower c hc
  apply no
  refine ⟨f,hf,?_⟩
  intro t
  have := hs t
  omega
#print axioms radius

-- A walk of n steps, including waits.
inductive Walk {X : Type} (E : X → X → Prop) : X → X → Nat → Prop where
  | nil (x) : Walk E x x 0
  | cons {x y z n} : E x y → Walk E y z n → Walk E x z (n+1)

theorem shortest (x y : V) : Walk step x y (d x y) ∧
    ∀ n, Walk step x y n → d x y ≤ n := by
  have lb (u v : V) (n : Nat) (w : Walk step u v n) : d u v ≤ n := by
    induction w with
    | nil a => exact Nat.le_of_eq ((graph.2.1 a a).mpr rfl)
    | @cons a b c k h _ ih =>
      have := graph.2.2.2.1 a b c h
      omega
  refine ⟨?_,lb x y⟩
  by_cases h : x = y
  · subst y; rw [(graph.2.1 x x).mpr rfl]; exact .nil _
  obtain ⟨z,hz,hlt⟩ := graph.2.2.2.2.1 x y h
  have w := (shortest z y).1
  have eq : d x y = d z y + 1 := by
    have := graph.2.2.2.1 x z y hz
    omega
  rw [eq]
  exact .cons hz w
termination_by d x y

-- Every nonempty induced subgraph has a simplicial vertex.
def Chordal : Prop := ∀ S : V → Prop, (∃ v, S v) →
  ∃ v, S v ∧ ∀ a b, S a → S b → step v a → step v b → step a b

theorem chordal : Chordal := by
  classical
  intro S h
  have aux (l : List V) (nonempty : ∃ x ∈ l, S x) :
      ∃ v ∈ l, S v ∧ ∀ a ∈ l, S a → a ≤ v := by
    induction l with
    | nil => simp at nonempty
    | cons x xs ih =>
      by_cases e : ∃ v ∈ xs, S v
      · obtain ⟨v,hv,sv,m⟩ := ih e
        by_cases p : S x ∧ v < x
        · refine ⟨x,by simp,p.1,?_⟩
          intro a ha sa
          rcases List.mem_cons.mp ha with rfl|ha
          · exact Nat.le_refl _
          · exact Nat.le_trans (m a ha sa) (Nat.le_of_lt p.2)
        · refine ⟨v,by simp [hv],sv,?_⟩
          intro a ha sa
          rcases List.mem_cons.mp ha with rfl|ha
          · exact Fin.not_lt.mp (fun hh => p ⟨sa,hh⟩)
          · exact m a ha sa
      · obtain ⟨v,hv,sv⟩ := nonempty
        have eq (a) (ha : a ∈ x::xs) (sa : S a) : a = x :=
          (List.mem_cons.mp ha).resolve_right (fun mem => e ⟨a,mem,sa⟩)
        refine ⟨x,by simp,eq v hv sv ▸ sv,?_⟩
        intro a ha sa
        rw [eq a ha sa]
        exact Nat.le_refl _
  obtain ⟨v,_,sv,m⟩ := aux (List.finRange 16) (by simpa using h)
  refine ⟨v,sv,?_⟩
  intro a b sa sb ea eb
  have ma := m a (by simp) sa
  have mb := m b (by simp) sb
  by_cases av : a = v
  · subst a; exact eb
  by_cases bv : b = v
  · subst b
    apply (graph.1 _ _).mpr
    rw [graph.2.2.1]
    exact (graph.1 _ _).mp ea
  exact graph.2.2.2.2.2.1 v a b (Nat.lt_of_le_of_ne ma (fun e => av (Fin.ext e))) (Nat.lt_of_le_of_ne mb (fun e => bv (Fin.ext e))) ea eb

structure Ret {X : Type} (E : X → X → Prop) where
  incl : X → V
  proj : V → X
  fixed : ∀ x, proj (incl x) = x
  edges : ∀ x y, E x y → step (incl x) (incl y)
  weak : ∀ x y, step x y → E (proj x) (proj y) ∨ proj x = proj y

-- A distance lower bound on the target, given by an integer potential.
def Far {X : Type} (E : X → X → Prop) (x y : X) (n : Nat) :=
  ∃ f : X → Nat, (∀ a b, E a b → f a ≤ f b + 1) ∧ n + f y ≤ f x

theorem transport {X : Type} {E : X → X → Prop} (R : Ret E)
    (x y : X) (n : Nat) (h : Far E x y n) : n ≤ d (R.incl x) (R.incl y) := by
  obtain ⟨f,hf,lowerBound⟩ := h
  have aux {a b k} (w : Walk step a b k) : f (R.proj a) ≤ f (R.proj b) + k := by
    induction w with
    | nil => simp
    | @cons u v z k e _ ih =>
      rcases R.weak u v e with he|he
      · have := hf _ _ he; omega
      · rw [he]; omega
  have := aux (shortest (R.incl x) (R.incl y)).1
  simp only [R.fixed] at this
  omega

theorem excluded {X : Type} {E : X → X → Prop} (R : Ret E) :
    (∀ x y, ¬ Far E x y 8) ∧
    (∀ x y z, Far E x y 7 → Far E x z 7 → ¬ Far E y z 7) := by
  constructor
  · intro x y h
    have := transport R x y _ h
    have := graph.2.2.2.2.2.2.1 (R.incl x) (R.incl y)
    omega
  · intro x y z h k l
    exact Nat.not_le_of_gt (graph.2.2.2.2.2.2.2 _ _ _ (transport R x y _ h)
      (transport R x z _ k)) (transport R y z _ l)
#print axioms excluded
#print axioms chordal

-- Mark each arm by its depth; for a clique centre mark the attachment
-- vertex too. Extra central vertices need no mark. More general targets
-- are allowed as long as edges respect these coordinates.
structure Arms {X : Type} (E : X → X → Prop) (gap len : Nat) where
  leaf : Fin 3 → X
  height : Fin 3 → X → Nat
  tag : Fin 3 → X → Nat
  long : ∀ i, height i (leaf i) ≥ len
  disjoint : ∀ i j, i ≠ j → ∀ x, height i x = 0 ∨ height j x = 0
  mark : ∀ i x, 0 < height i x → tag i x = gap
  other : ∀ i j, i ≠ j → ∀ x, 0 < height j x → tag i x = 0
  unit : ∀ i x y, E x y → height i x ≤ height i y + 1 ∧ height i y ≤ height i x + 1
  separate : ∀ i j, i ≠ j → ∀ x y, E x y → height i x = 0 ∨ height j y = 0
  centre : ∀ i x y, E x y → tag i x ≤ tag i y + 1
  change : ∀ i j x y, E x y → tag i x ≠ tag i y → height j x = 0 ∧ height j y = 0

theorem armsFar {X : Type} {E : X → X → Prop} {g l : Nat}
    (A : Arms E g l) (hl : 0 < l) (i j : Fin 3) (ne : i ≠ j) :
    Far E (A.leaf i) (A.leaf j) (l+l+g) := by
  refine ⟨fun x => A.height i x + A.tag i x + (l - A.height j x), ?_, ?_⟩
  · intro a b h
    dsimp only
    have hi := A.unit i a b h
    have hj := A.unit j a b h
    have hs := A.separate i j ne a b h
    have hc := A.centre i a b h
    by_cases ht : A.tag i a = A.tag i b
    · omega
    · have := A.change i i a b h ht
      have := A.change i j a b h ht
      omega
  · dsimp only
    have ha := A.long i
    have hb := A.long j
    have := A.disjoint i j ne (A.leaf i)
    have := A.disjoint i j ne (A.leaf j)
    have := A.mark i (A.leaf i) (by omega)
    have := A.other i j ne (A.leaf j) (by omega)
    omega

theorem counterexample :
    Chordal ∧ (∀ x y, ∃ n, Walk step x y n) ∧
    (Wins 2 ∧ ∀ r, r < 2 → ¬ Wins r) ∧
    ∀ (X : Type) (E : X → X → Prop), Ret E → (Arms E 0 4 → False) ∧
      (Arms E 1 3 → False) := by
  refine ⟨chordal,fun x y => ⟨_,(shortest x y).1⟩,radius,?_⟩
  intro X E R
  constructor
  · intro A
    exact (excluded R).1 _ _ (armsFar A (by decide) 0 1 (by decide))
  · intro A
    exact (excluded R).2 _ _ _ (armsFar A (by decide) 0 1 (by decide))
      (armsFar A (by decide) 0 2 (by decide)) (armsFar A (by decide) 1 2 (by decide))
#print axioms counterexample
end Patrol
