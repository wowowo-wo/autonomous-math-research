import Std
/-!
Rectangular grid, one published patrol. Lengths are numbers of vertices.
The cop moves first. Escaping distance k means safety at radius k-1.
-/
namespace Rect
abbrev V := Int × Int
def inside (n m : Nat) (p : V) : Prop :=
  0 ≤ p.1 ∧ p.1 < n ∧ 0 ≤ p.2 ∧ p.2 < m

def dist (p q : V) : Nat :=
  (p.1 - q.1).natAbs + (p.2 - q.2).natAbs

def Legal (n m : Nat) (c : Nat → V) : Prop :=
  ∀ t, inside n m (c t) ∧ dist (c t) (c (t+1)) ≤ 1

def Avoid (k : Nat) (c f : Nat → V) : Prop :=
  ∀ t, k ≤ dist (c t) (f t) ∧ k ≤ dist (c (t+1)) (f t)

def Wins (n m r : Nat) : Prop :=
  ∃ c, Legal n m c ∧ ¬ ∃ f, Legal n m f ∧ Avoid (r+1) c f

def Square (k : Nat) : Prop :=
  ∀ c, Legal (2*k) (2*k) c → ∃ f, Legal (2*k) (2*k) f ∧ Avoid k c f

theorem sweep {n m : Nat} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    Wins n m (n/2) := by
  let c : Nat → V := fun t => (↑(n/2), ↑(min t (m-1)))
  have legal : Legal n m c := by
    intro t
    simp only [c, inside, dist]
    omega
  refine ⟨c, legal, ?_⟩
  rintro ⟨f, leg, av⟩
  have ahead (t : Nat) (ht : t < m) : (t : Int) < (f t).2 := by
    induction t with
    | zero =>
      have a := (leg 0).1
      have b := (av 0).1
      simp only [inside, dist, c] at a b
      omega
    | succ t ih =>
      have x := ih (by omega)
      have a := leg t
      have b := (leg (t+1)).1
      have y := (av t).2
      have z := (av (t+1)).1
      simp only [inside, dist, c] at a b y z
      omega
  have last := ahead (m-1) (by omega)
  have lim := (leg (m-1)).1.2.2.2
  omega

def clip (k : Nat) (p : V) : V := (min p.1 (2*(k:Int)-1), min p.2 (2*(k:Int)-1))

theorem clipLegal {k n m : Nat} (hk : 0 < k) {c : Nat → V} (hc : Legal n m c) :
    Legal (2*k) (2*k) (fun t => clip k (c t)) := by
  intro t
  have a := hc t
  simp only [inside,dist,clip] at a ⊢
  omega

theorem clipNear {p q : V} {k : Nat} (hq : inside (2*k) (2*k) q) :
    dist (clip k p) q ≤ dist p q := by
  simp only [inside,dist,clip] at hq ⊢
  omega

theorem fromSquare {n m : Nat} (hn : 1 ≤ n) (hm : n ≤ m) (hs : Square (n/2)) :
    Wins n m (n/2) ∧ ∀ r, r < n/2 → ¬ Wins n m r := by
  refine ⟨sweep hn (by omega), ?_⟩
  rintro r hr ⟨c,hc,bad⟩
  obtain ⟨f,leg,av⟩ := hs _ (clipLegal (by omega) hc)
  apply bad
  refine ⟨f, ?_, ?_⟩
  · intro t
    obtain ⟨a,b⟩ := leg t
    refine ⟨?_,b⟩
    unfold inside at *
    omega
  · intro t
    exact ⟨Nat.le_trans hr (Nat.le_trans (av t).1 (clipNear (leg t).1)),
      Nat.le_trans hr (Nat.le_trans (av t).2 (clipNear (leg t).1))⟩

theorem smallSquare {k : Nat} (hk : k ≤ 1) : Square k := by
  intro c hc
  let f : Nat → V := fun t => (1 - (c t).1, 1 - (c t).2)
  refine ⟨f, ?_, ?_⟩
  · intro t
    have a := hc t
    simp only [inside, dist, f] at a ⊢
    omega
  · intro t
    have a := hc t
    simp only [inside, dist, f] at a ⊢
    omega

def Safe (k : Nat) (c : Nat → V) (t : Nat) (x : V) : Nat → Prop
  | 0 => inside (2*k) (2*k) x ∧ k ≤ dist (c t) x
  | r+1 => inside (2*k) (2*k) x ∧ k ≤ dist (c t) x ∧ k ≤ dist (c (t+1)) x ∧
    ∃ y, dist x y ≤ 1 ∧ Safe k c (t+1) y r

theorem mono {k : Nat} {c : Nat → V} {n m : Nat} (h : m ≤ n) (t : Nat) (x : V)
    (s : Safe k c t x n) : Safe k c t x m := by
  induction m generalizing n t x with
  | zero =>
    cases n with
    | zero => exact s
    | succ n => exact ⟨s.1,s.2.1⟩
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨a,b,d,y,e,f⟩ := s
      exact ⟨a,b,d,y,e,ih (by omega : m ≤ n) _ _ f⟩

theorem compact {k : Nat} (P : V → Nat → Prop)
    (dec : ∀ x m n, m ≤ n → P x n → P x m)
    (bound : ∀ x, P x 0 → inside (2*k) (2*k) x)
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
  let I := List.range (2*k)
  obtain ⟨n,hn⟩ := aux (I.flatMap fun i => I.map fun (j : Nat) => (Int.ofNat i, Int.ofNat j))
  obtain ⟨x,hx⟩ := h n
  apply hn x _ hx
  have b := bound x (dec x 0 _ (by omega) hx)
  simp only [List.mem_flatMap, List.mem_map, I, List.mem_range]
  refine ⟨x.1.toNat, ?_, x.2.toNat, ?_, Prod.ext ?_ ?_⟩ <;> simp only [inside] at b <;> (try dsimp) <;> omega

theorem infinite {k : Nat} {c : Nat → V} (finite : ∀ n, ∃ x, Safe k c 0 x n) :
    ∃ f, Legal (2*k) (2*k) f ∧ Avoid k c f := by
  classical
  have start : ∃ x, ∀ n, Safe k c 0 x n :=
    compact _ (fun x _ _ h => mono h _ x) (fun _ h => h.1) finite
  let State := fun t => {x : V // ∀ n, Safe k c t x n}
  have go (t : Nat) (x : State t) : ∃ y : State (t+1), dist x.val y.val ≤ 1 := by
    have all : ∀ n, ∃ y, dist x.val y ≤ 1 ∧ Safe k c (t+1) y n :=
      fun n => (x.property (n+1)).2.2.2
    obtain ⟨y,hy⟩ := compact (k:=k) (fun y n => dist x.val y ≤ 1 ∧ Safe k c (t+1) y n)
      (fun _ _ _ h s => ⟨s.1,mono h _ _ s.2⟩) (fun _ h => h.2.1) all
    exact ⟨⟨y,fun n => (hy n).2⟩,(hy 0).1⟩
  let walk : ∀ t, State t := Nat.rec (motive := State)
    ⟨start.choose,start.choose_spec⟩ (fun t x => (go t x).choose)
  exact ⟨fun t => (walk t).val, fun t => ⟨((walk t).property 0).1,(go t (walk t)).choose_spec⟩,
    fun t => ⟨((walk t).property 1).2.1, ((walk t).property 1).2.2.1⟩⟩

end Rect
