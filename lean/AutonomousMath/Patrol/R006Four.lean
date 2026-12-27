import Std
namespace Four
abbrev I := Fin 4
abbrev V := I × Nat
def join (u i : I) := u = i ∨ u.val = (i.val+1)%4
instance (u i : I) : Decidable (join u i) := by unfold join; infer_instance
def gap (i j : I) : Nat := if i.val = (j.val+2)%4 then 1 else 0

theorem finiteFacts :
    (∀ i, join i i) ∧
    (∀ i j, gap i j = gap j i) ∧
    (∀ i j, gap i j ≤ 1) ∧
    (∀ i j, gap i j = 1 → ∀ u, join u i → ¬ join u j) ∧
    (∀ i j, gap i j = 0 → ∃ u, join u i ∧ join u j) ∧
    (∀ i j k, gap i j = 1 → gap i k = 1 → gap j k = 0) ∧
    (∀ k i, i ≠ k → ∃ j, j ≠ k ∧ j ≠ i ∧
      (gap k i = 1 ∨ gap k j = 1) ∧ ∃ u, join u i ∧ join u j ∧ ¬ join u k) ∧
    (∀ i : I, ∃ j, j ≠ i) := by decide +kernel

abbrev self (i : I) := finiteFacts.1 i
abbrev swap (i j : I) := finiteFacts.2.1 i j
abbrev small (i j : I) := finiteFacts.2.2.1 i j
abbrev disj (i j : I) := finiteFacts.2.2.2.1 i j
abbrev common (i j : I) := finiteFacts.2.2.2.2.1 i j
abbrev unique (i j k : I) := finiteFacts.2.2.2.2.2.1 i j k
abbrev recover (k i : I) := finiteFacts.2.2.2.2.2.2.1 k i
abbrev other (i : I) := finiteFacts.2.2.2.2.2.2.2 i

def d (p q : V) : Nat :=
 if p.2 = 0 then
   if q.2 = 0 then (if p.1 = q.1 then 0 else 1)
   else q.2 + (if join p.1 q.1 then 0 else 1)
 else if q.2 = 0 then p.2 + (if join q.1 p.1 then 0 else 1)
 else if p.1 = q.1 then p.2-q.2+(q.2-p.2) else p.2+q.2+gap p.1 q.1
def step (p q : V) := d p q ≤ 1
def valid (r : Nat) (p : V) := p.2 ≤ 2*r+1
def Legal (r : Nat) (c : Nat → V) := ∀ t, valid r (c t) ∧ step (c t) (c (t+1))
def Avoid (s : Nat) (c f : Nat → V) := ∀ t, s < d (c t) (f t) ∧ s < d (c (t+1)) (f t)
def Wins (r s : Nat) := ∃ c, Legal r c ∧ ¬ ∃ f, Legal r f ∧ Avoid s c f

theorem symm (p q) : d p q = d q p := by
  unfold d
  rw [swap q.1 p.1]
  repeat' first | omega | split
  all_goals grind
theorem rev {p q} (h : step p q) : step q p := by unfold step;rw [symm]; exact h
theorem same (i : I) (x y : Nat) : d (i,x) (i,y) = x-y+(y-x) := by
  simp only [d,self,ite_true]
  repeat' first | omega | split
theorem stay (p) : step p p := by obtain ⟨i,x⟩ := p; simp [step,same]
theorem along {i : I} {x y : Nat} (a : x ≤ y+1) (b : y ≤ x+1) :
    step (i,x) (i,y) := by unfold step;rw [same];omega
theorem coreStep (u v : I) : step (u,0) (v,0) := by
  simp [step,d]; split <;> omega
theorem first {u i : I} (h : join u i) : step (u,0) (i,1) := by simp [step,d,h]
theorem edge_core {u i : I} {h : Nat} (p : 0 < h) (s : step (u,0) (i,h)) :
    h = 1 ∧ join u i := by
  simp only [step,d,ite_true,Nat.ne_of_gt p,ite_false] at s
  split at s <;> first | exact ⟨by omega,by assumption⟩ | omega
theorem edge_pos {i j : I} {h g : Nat} (p : 0 < h) (q : 0 < g)
    (s : step (i,h) (j,g)) : i = j ∧ h ≤ g+1 ∧ g ≤ h+1 := by
  simp only [step,d,Nat.ne_of_gt p,Nat.ne_of_gt q,ite_false] at s
  split at s <;> first | exact ⟨by assumption,by omega,by omega⟩ | omega

def Low (r : Nat) (p x : V) := valid r x ∧ r < d p x
abbrev SetV := V → Prop
def Lift (r : Nat) (p q : V) (s t : SetV) :=
  ∀ x, s x → ∀ y, step y x → Low r p y → Low r q y → t y
theorem keep {r p q s t} (L : Lift r p q s t) {x} (a : s x) (b : Low r p x) (c : Low r q x) :
    t x := L x a x (stay _) b c
def Core (r : Nat) (u : I) (s : SetV) :=
  ∃ a : I, ∀ j, j ≠ a → ∃ z, s (j,z) ∧ r ≤ z ∧ z ≤ r+2 ∧
   (z = r → ¬ join u j) ∧ (z = r+2 → join u j)
def Pre (r : Nat) (k : I) (h : Nat) (s : SetV) :=
  ∃ a : I, (k ≠ a → ∃ z, s (k,z) ∧ r+h+1 ≤ z ∧ z ≤ r+h+2) ∧
    ∀ j, j ≠ a → j ≠ k → s (j,r+1) ∧ s (j,r+2-h-gap k j)
def token (r : Nat) (k : I) (h : Nat) (j : I) (x : V) :=
  (x.1 = j ∧ 0 < x.2 ∧ x.2 ≤ r+1 ∧ r < h+x.2+gap k j) ∨
  (h = r ∧ gap k j = 1 ∧ x.2 = 0 ∧ join x.1 j)
def Post (r : Nat) (k : I) (h : Nat) (s : SetV) :=
  ∀ j, j ≠ k → ∃ x, s x ∧ token r k h j x
def peak (r : Nat) (k j : I) (x : V) :=
  token r k r j x ∨
  (∃ u, x = (u,0) ∧ join u j ∧ ¬ join u k) ∨
  ∃ i, i ≠ k ∧ x = (i,1) ∧ gap k j = 1 ∧ ∃ u, join u j ∧ join u i
def High (r : Nat) (k : I) (s : SetV) :=
  ∀ j, j ≠ k → ∃ x, s x ∧ peak r k j x
def Good (r : Nat) (p : V) (s : SetV) : Prop :=
  if p.2 = 0 then Core r p.1 s
  else if p.2 ≤ r then Pre r p.1 p.2 s ∨ Post r p.1 p.2 s
  else High r p.1 s

end Four
