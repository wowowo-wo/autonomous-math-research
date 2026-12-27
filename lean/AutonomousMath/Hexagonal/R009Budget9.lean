import Std
namespace Hex.Bands
/-- Contributions of a collection of stacks pointing in one direction.
    x counts B and C. leak counts opposite-band cells from A, B and C only.
    across counts opposite-band cells from all four types. -/
structure Totals where
  n : Nat
  x : Nat
  d : Nat
  own : Nat
  across : Nat
  edge : Nat
  away : Nat
  leak : Nat

def plus (u v : Totals) : Totals :=
  ⟨u.n+v.n,u.x+v.x,u.d+v.d,u.own+v.own,u.across+v.across,
    u.edge+v.edge,u.away+v.away,u.leak+v.leak⟩

structure Budget (u : Totals) : Prop where
  both : u.own+u.across+2*(u.x+u.d) ≤ 15*u.n
  edge : u.edge + 3*u.d + u.x + u.leak ≤ 8*u.n
  home : u.own + 6*u.d + u.away + 3*u.leak ≤ 15*u.n
  opposite : u.away ≤ u.d
  spill : u.leak ≤ 2*u.x
  distant : u.across ≤ u.leak + 5*u.d

theorem Budget.add {u v : Totals} (h : Budget u) (g : Budget v) : Budget (plus u v) := by
  constructor
  · have := Nat.add_le_add h.both g.both
    simp only [plus];omega
  · have := Nat.add_le_add h.edge g.edge
    simp only [plus];omega
  · have := Nat.add_le_add h.home g.home
    simp only [plus];omega
  · have := Nat.add_le_add h.opposite g.opposite
    simp only [plus];omega
  · have := Nat.add_le_add h.spill g.spill
    simp only [plus];omega
  · have := Nat.add_le_add h.distant g.distant
    simp only [plus];omega

def Target (u v : Totals) (c : Nat) :=
  u.n=4 ∧ u.d=0 ∧ 31 ≤ u.edge ∧ v.d+c=1 ∧ v.leak ≤ 1

theorem reason (p q : Totals) (hp : Budget p) (hq : Budget q) (small : p.n=4) (large : q.n=5)
      (cost : p.d+p.x+q.d+q.x ≤ 3) (rim : 32 ≤ p.edge + q.away)
      (near : 64 ≤ p.own + q.across) (far : 64 ≤ q.own + p.across) :
      Target p q 0 := by
    rcases hp with ⟨a₁,b₁,d₁,e₁,s₁,f₁⟩
    rcases hq with ⟨a₂,b₂,d₂,e₂,s₂,f₂⟩
    have noD : p.d=0 := by clear near far a₁ a₂ d₁ d₂ f₁ f₂;omega
    have balance : p.leak ≤ q.away := by clear near far a₁ a₂ d₁ d₂ f₁ f₂;omega
    have hi : q.d ≤ 1 := by
      clear a₁ a₂ d₁ near b₂ f₂
      omega
    have one : q.d=1 := by
      by_cases z : q.d=0
      · have nop : p.across=0 := by clear near far a₁ a₂ d₁ d₂ b₂ f₂; omega
        have lost : 4 ≤ q.leak := by clear far a₁ a₂ b₁ b₂ d₂ f₁;omega
        clear near a₁ a₂ d₁ b₁ b₂ f₁ f₂
        omega
      omega
    have none : p.leak=0 := by
      clear near far a₁ a₂ b₂ d₁ d₂ f₁ f₂
      by_cases hx : p.x=0
      · omega
      omega
    have spill : q.leak ≤ 1 := by clear near a₁ a₂ b₁ b₂ d₁ f₂;omega
    unfold Target
    clear near far a₁ a₂ b₂ d₁ d₂ f₁ f₂
    omega

/-- m and n count the two outer rows covered by central stacks.
    The order of the two sides is chosen after counting. -/
theorem turn {u v : Totals} {c m n : Nat} (h : Budget u) (g : Budget v)
    (nine : u.n + v.n + c = 9)
    (bands : 128 ≤ u.own + u.across + v.own + v.across + 10*c)
    (top : 64 ≤ u.own + v.across + 10*c)
    (bottom : 64 ≤ v.own + u.across + 10*c)
    (first : 32 ≤ u.edge + v.away + m)
    (last : 32 ≤ v.edge + u.away + n)
    (tips : m+n ≤ 2*c) :
    Target u v c ∨ Target v u c := by
  have budget : 2*(u.x+v.x+u.d+v.d) + 5*c ≤ 7 := by
    have := Nat.add_le_add h.both g.both
    clear top bottom first last tips
    omega
  clear bands
  have un : 4 ≤ u.n := by
    have := g.opposite
    have e := h.edge
    clear top bottom last
    omega
  have vn : 4 ≤ v.n := by
    have e := g.edge
    have o := h.opposite
    clear top bottom first
    omega
  by_cases centre : c=1
  · clear top bottom
    have e := h.edge
    have f := g.edge
    have d := h.opposite
    have k := g.opposite
    have ud : u.d=0 := by clear last f d;omega
    have vd : v.d=0 := by clear first e k;omega
    have ua : u.away=0 := by omega
    have va : v.away=0 := by omega
    have ul : u.leak ≤ 1 := by have := h.spill;clear last f;omega
    have vl : v.leak ≤ 1 := by have := g.spill;clear first e;omega
    clear e f d k budget
    unfold Target
    by_cases orientation : m ≤ n
    · left;omega
    · right;omega
  have zero : c = 0 := by omega
  rw [zero]
  have hu := h
  have hv := g
  by_cases small : u.n=4
  · exact .inl (reason u v hu hv small (by omega) (by omega) (by omega) (by omega) (by omega))
  exact .inr (reason v u hv hu (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
#print axioms turn
end Hex.Bands
