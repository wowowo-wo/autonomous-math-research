import Std

namespace Cooling
variable {V : Type} (d : V → V → Int) (A B : V → Int)

def Slot (A B : V → Int) (t : Int) (v : V) : Prop :=
  t < A v ∧ B v ≤ t

-- Connectivity in cut form, with distance one on crossing edges.
def Connected (d : V → V → Int) : Prop :=
  ∀ P : V → Prop, (∃ x, P x) → (∃ y, ¬ P y) →
    ∃ x y, P x ∧ ¬ P y ∧ d x y = 1

theorem level (conn : Connected d) (f : V → Int)
    (lip : ∀ x y, d x y = 1 → f y ≤ f x + 1)
    (lo : ∃ x, f x < 3) (hi : ∃ y, 3 ≤ f y) :
    ∃ x, f x = 3 := by
  obtain ⟨b,hb⟩ := hi
  obtain ⟨x,y,hx,hy,hxy⟩ := conn (fun z => f z < 3) lo ⟨b, by omega⟩
  have := lip x y hxy
  exact ⟨y, by omega⟩

theorem dsd (conn : Connected d)
    (aLip : ∀ x y, d x y = 1 → A y ≤ A x + 1)
    (bLip : ∀ x y, d x y = 1 → B y ≤ B x + 1)
    (gap : ∀ x, B x < A x)
    (dist : ∀ x y, x ≠ y → 1 ≤ d x y)
    (noTri : ∀ x u y, x ≠ y → d x u = 1 → d u y = 1 → 2 ≤ d x y)
    (l u r : V) (hl : A l = 1) (hr : B r = 5)
    (ha : 4 ≤ A u) (hb : B u ≤ 2) :
    ∃ p q, Slot A B 2 p ∧ Slot A B 3 q ∧ 2 ≤ d p q := by
  have gl := gap l
  have gr := gap r
  obtain ⟨x,hx⟩ := level d conn A aLip ⟨l, by omega⟩ ⟨r, by omega⟩
  obtain ⟨y,hy⟩ := level d conn B bLip ⟨l, by omega⟩ ⟨r, by omega⟩
  have gx := gap x
  have gy := gap y
  have sx : Slot A B 2 x := by unfold Slot; omega
  have sy : Slot A B 3 y := by unfold Slot; omega
  by_cases h : 2 ≤ d x u
  · exact ⟨x, u, sx, by unfold Slot; omega, h⟩
  by_cases k : 2 ≤ d u y
  · exact ⟨u, y, by unfold Slot; omega, sy, k⟩
  have hxu := dist x u (by intro e; subst x; omega)
  have huy := dist u y (by intro e; subst y; omega)
  exact ⟨x, y, sx, sy, noTri x u y (by intro e; subst x; omega)
    (by omega) (by omega)⟩

theorem bound (m b n rounds : Nat) (cost : 4*b ≤ m)
    (base : m ≤ n+b) (last : rounds ≤ m+1) :
    rounds ≤ 4*n/3+1 ∧ rounds ≤ 4*(n+1)/3 := by omega

#print axioms dsd
#print axioms bound
end Cooling
