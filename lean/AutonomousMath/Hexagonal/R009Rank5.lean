import R009Account
namespace Hex.Five
open Tree

structure Cut where
  base : Int
  left : V → Bool

structure Correct (w : Nat) (t : Tree) (c : Cut) : Prop where
  first : (c.base,2) ∈ t.cells
  next : (c.base+1,2) ∈ t.cells
  root : t.root.1=c.base ∨ t.root.1=c.base+1
  inside : ∀ x ∈ t.cells, c.left x = false
  small : ∀ x, Fits w 5 x → x ∉ t.cells → c.left x = true → x.1 ≤ c.base+1
  large : ∀ x, Fits w 5 x → x ∉ t.cells → c.left x = false → c.base ≤ x.1
  barrier : ∀ x y, Fits w 5 x → Fits w 5 y → x ∉ t.cells → y ∉ t.cells →
    Adj x y → c.left x = c.left y
  allow : Allowed ((HP 5 w).countP c.left) (t.mass,1)

def LocalCuts := ∀ (w : Nat) (t : Tree), t.Built → 31 ≤ t.mass →
    (∀ p ∈ t.cells, Fits w 5 p) → ∃ c, Correct w t c

theorem apart {l : List Tree} (nd : (support l).Nodup) {a b : Tree}
    (ha : a ∈ l) (hb : b ∈ l) (ne : a ≠ b) {x : V} (e : x ∈ a.cells) : x ∉ b.cells := by
  intro f
  induction l with
  | nil => simp at ha
  | cons s l ih =>
    change (s.cells ++ support l).Nodup at nd
    obtain ⟨_,n,g⟩ := List.nodup_append.mp nd
    rcases List.mem_cons.mp ha with rfl|a'
    · rcases List.mem_cons.mp hb with rfl|b'
      · exact ne rfl
      exact g x e x (List.mem_flatMap.mpr ⟨_,b',f⟩) rfl
    rcases List.mem_cons.mp hb with rfl|b'
    · exact g x f x (List.mem_flatMap.mpr ⟨_,a',e⟩) rfl
    exact ih n a' b'

theorem uniqueStack {l : List Tree} (nd : (support l).Nodup) : l.Nodup := by
  induction l with
  | nil => simp
  | cons s l ih =>
    change (s.cells ++ support l).Nodup at nd
    obtain ⟨_,n,g⟩ := List.nodup_append.mp nd
    exact List.nodup_cons.mpr ⟨fun e => g _ s.root_mem _
      (List.mem_flatMap.mpr ⟨s,e,s.root_mem⟩) rfl,ih n⟩

variable {w : Nat} {l : List Tree} {a b : Tree} {f : Tree → Cut}
structure System (w : Nat) (l : List Tree) (f : Tree → Cut) : Prop where
  nd : (support l).Nodup
  fit : ∀ t ∈ l, ∀ x ∈ t.cells, Fits w 5 x
  legal : ∀ t ∈ l, t.legal
  valid : ∀ t ∈ l, 31 ≤ t.mass → Correct w t (f t)

theorem gap (sys : System w l f) (ha : a ∈ l) (hb : b ∈ l) (ne : a ≠ b)
    (ma : 31 ≤ a.mass) (mb : 31 ≤ b.mass) :
    (f a).base+1 < (f b).base ∨ (f b).base+1 < (f a).base := by
  have p := sys.valid a ha ma
  have q := sys.valid b hb mb
  have diff {i j : Int} (e : (i,2) ∈ a.cells) (h : (j,2) ∈ b.cells) : i ≠ j :=
    fun eq => apart sys.nd ha hb ne e (eq.symm ▸ h)
  have x := diff p.first q.first
  have y := diff p.next q.first
  have z := diff p.first q.next
  omega

open Classical in
noncomputable def vote (f : Tree → Cut) (u t : Tree) : Nat :=
  if 31 ≤ u.mass then if t=u then 1 else if (f u).left t.root then 0 else 2 else 0

noncomputable def key (l : List Tree) (f : Tree → Cut) (t : Tree) :=
  (l.map fun u => vote f u t).sum

theorem strictly {X : Type} {l : List X} {s : X} {p q : X → Nat}
    (h : ∀ x ∈ l, p x ≤ q x) (e : s ∈ l) (v : p s < q s) :
    (l.map p).sum < (l.map q).sum := by
  have mono (k : List X) (h : ∀ x ∈ k, p x ≤ q x) : (k.map p).sum ≤ (k.map q).sum := by
    induction k with
    | nil => simp
    | cons x k ih =>
      simp only [List.map_cons,List.sum_cons]
      exact Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))
  induction l with
  | nil => simp at e
  | cons x l ih =>
    have b := h x (by simp)
    have c : ∀ y ∈ l, p y ≤ q y := fun y hy => h y (by simp [hy])
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp e with rfl|e
    · have := mono l c;omega
    have := ih c e
    omega

theorem bounds (sys : System w l f) (ha : a ∈ l) (hb : b ∈ l) (ma : 31 ≤ a.mass) :
    vote f a b ≤ 2 ∧ (vote f a b < 2 → b.root.1 ≤ (f a).base+1) ∧
    (0 < vote f a b → (f a).base ≤ b.root.1) := by
  have k := sys.valid a ha ma
  by_cases ne : b=a
  · subst b
    have := k.root
    simp [vote,ma]
    omega
  have p := sys.fit b hb _ b.root_mem
  have d := apart sys.nd hb ha ne b.root_mem
  cases e : (f a).left b.root with
  | true => simp [vote,ma,ne,e,k.small _ p d e]
  | false => simp [vote,ma,ne,e,k.large _ p d e]

theorem ordered (sys : System w l f) (ha : a ∈ l) (hb : b ∈ l) (ma : 31 ≤ a.mass)
    (ne : b ≠ a) :
    ((f a).left b.root = true → key l f b < key l f a) ∧
    ((f a).left b.root = false → key l f a < key l f b) := by
  have root := (sys.valid a ha ma).root
  have pair (u : Tree) (hu : u ∈ l) (e : a ≠ u) (m : 31 ≤ u.mass) :
      ((f a).left b.root = true → vote f u b ≤ vote f u a) ∧
      ((f a).left b.root = false → vote f u a ≤ vote f u b) := by
    obtain ⟨a2,as',al⟩ := bounds sys hu ha m
    obtain ⟨b2,bs,bl⟩ := bounds sys hu hb m
    have p := sys.fit b hb _ b.root_mem
    have d := apart sys.nd hb ha ne b.root_mem
    have k := sys.valid a ha ma
    have g := gap sys ha hu e ma m
    constructor
    · intro t
      have := k.small _ p d t
      omega
    · intro t
      have := k.large _ p d t
      omega
  constructor
  · intro e
    have strict : vote f a b < vote f a a := by simp [vote,ma,ne,e]
    apply strictly _ ha strict
    intro u hu
    by_cases k : a=u
    · subst u;exact Nat.le_of_lt strict
    by_cases m : 31 ≤ u.mass
    · exact (pair u hu k m).1 e
    simp [vote,m]
  intro e
  have strict : vote f a a < vote f a b := by simp [vote,ma,ne,e]
  apply strictly _ ha strict
  intro u hu
  by_cases k : a=u
  · subst u;exact Nat.le_of_lt strict
  by_cases m : 31 ≤ u.mass
  · exact (pair u hu k m).2 e
  simp [vote,m]

theorem monoColor {c : Cut} (t : Tree) (legal : t.legal)
    (edge : ∀ x ∈ t.cells, ∀ y ∈ t.cells, Adj x y → c.left x=c.left y) :
    ∀ x ∈ t.cells, c.left x=c.left t.root := by
  induction t with
  | seed p => simp [cells,root]
  | merge a b ia ib =>
    have l (x : V) (hx : x ∈ b.cells) : x ∈ (merge a b).cells := List.mem_append_left _ hx
    have r (x : V) (hx : x ∈ a.cells) : x ∈ (merge a b).cells := List.mem_append_right _ hx
    intro x hx
    rcases List.mem_append.mp hx with h|h
    · have k := ib legal.2.1 (fun u hu v hv => edge _ (l u hu) _ (l v hv)) x h
      exact k.trans (edge _ (r _ a.root_mem) _ (l _ b.root_mem) legal.2.2.1).symm
    exact ia legal.1 (fun u hu v hv => edge _ (r u hu) _ (r v hv)) x h

theorem constantColor (sys : System w l f) (ha : a ∈ l) (hb : b ∈ l) (ma : 31 ≤ a.mass)
    (ne : b ≠ a) : ∀ x ∈ b.cells, (f a).left x = (f a).left b.root :=
  monoColor b (sys.legal b hb) (fun x hx y hy =>
    (sys.valid a ha ma).barrier x y (sys.fit b hb x hx) (sys.fit b hb y hy)
      (apart sys.nd hb ha ne hx) (apart sys.nd hb ha ne hy))
#print axioms ordered
#print axioms constantColor
end Hex.Five
