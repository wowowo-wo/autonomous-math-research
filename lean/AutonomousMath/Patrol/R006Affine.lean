import R006Abstract
namespace Rect

structure U where
  x : Nat
  y : Nat
  z : Nat
  deriving Inhabited

structure F where
  c : Int
  x : Int
  y : Int
  z : Int
  deriving Inhabited

structure M where
  c : Nat
  v : Nat
  deriving Inhabited
def M.ev (m : M) (u : Nat) := m.c + m.v * u
structure Subst where
  x : M
  y : M
  z : M
  deriving Inhabited
def Subst.ev (s : Subst) (u : U) : U := ⟨s.x.ev u.x,s.y.ev u.y,s.z.ev u.z⟩

def F.ev (a : F) (t : U) : Int := a.c + a.x*t.x + a.y*t.y + a.z*t.z
def F.app (a : F) (s : Subst) : F :=
  ⟨a.c + a.x*s.x.c + a.y*s.y.c + a.z*s.z.c, a.x*s.x.v, a.y*s.y.v, a.z*s.z.v⟩
def F.shift (a : F) (d : Int) : F := {a with c := a.c+d}
def F.lit (n : Int) : F := ⟨n,0,0,0⟩
def F.add (a b : F) : F := ⟨a.c+b.c,a.x+b.x,a.y+b.y,a.z+b.z⟩
def F.sub (a b : F) : F := ⟨a.c-b.c,a.x-b.x,a.y-b.y,a.z-b.z⟩
def F.le (a b : F) : Bool := a.c ≤ b.c && a.x ≤ b.x && a.y ≤ b.y && a.z ≤ b.z
theorem unand {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by simpa using h
def F.eq (a b : F) : Bool := a.le b && b.le a

@[simp] theorem ev_app (a : F) (s : Subst) (t : U) : (a.app s).ev t = a.ev (s.ev t) := by
  simp only [F.ev,F.app,Subst.ev,M.ev,Int.natCast_add,Int.natCast_mul,Int.mul_add,Int.mul_assoc]
  omega
@[simp] theorem ev_shift (a : F) (d : Int) (t : U) : (a.shift d).ev t = a.ev t + d := by
  simp only [F.ev,F.shift];omega
@[simp] theorem ev_lit (d : Int) (t : U) : (F.lit d).ev t = d := by simp [F.ev,F.lit]
@[simp] theorem ev_add (a b : F) (t : U) : (a.add b).ev t = a.ev t + b.ev t := by
  simp only [F.ev,F.add,Int.add_mul];omega
@[simp] theorem ev_sub (a b : F) (t : U) : (a.sub b).ev t = a.ev t - b.ev t := by
  simp only [F.ev,F.sub,Int.sub_mul];omega

theorem le_of {a b : F} (t : U) (h : a.le b = true) : a.ev t ≤ b.ev t := by
  simp only [F.le,Bool.and_eq_true,decide_eq_true_eq] at h
  have ex := Int.mul_le_mul_of_nonneg_right h.1.1.2 (Int.natCast_nonneg t.x)
  have ey := Int.mul_le_mul_of_nonneg_right h.1.2 (Int.natCast_nonneg t.y)
  have ez := Int.mul_le_mul_of_nonneg_right h.2 (Int.natCast_nonneg t.z)
  unfold F.ev; omega

theorem eq_of {a b : F} (t : U) (h : a.eq b = true) : a.ev t = b.ev t := by
  obtain ⟨p,q⟩ := unand h
  exact Int.le_antisymm (le_of t p) (le_of t q)

structure Pt where
  x : F
  y : F
  deriving Inhabited
def Pt.ev (p : Pt) (t : U) : V := (p.x.ev t,p.y.ev t)
def Pt.app (p : Pt) (s : Subst) : Pt := ⟨p.x.app s,p.y.app s⟩
def Pt.shift (p : Pt) (d : V) : Pt := ⟨p.x.shift d.1,p.y.shift d.2⟩
def Pt.eq (p q : Pt) : Bool := p.x.eq q.x && p.y.eq q.y
def Pt.le (p q : Pt) : Bool := p.x.le q.x && p.y.le q.y
def Pt.valid (p : Pt) (k : F) : Bool := (F.lit 0).le p.x && (F.lit 0).le p.y &&
  p.x.le ((k.add k).shift (-1)) && p.y.le ((k.add k).shift (-1))
def Pt.out (p : Pt) (k : F) : Bool := p.x.le (F.lit (-1)) || p.y.le (F.lit (-1)) ||
  (k.add k).le p.x || (k.add k).le p.y
def mv (p d : V) : V := (p.1+d.1,p.2+d.2)

@[simp] theorem pt_app (p : Pt) (s : Subst) (t : U) : (p.app s).ev t = p.ev (s.ev t) := by
  simp [Pt.ev,Pt.app]
@[simp] theorem pt_shift (p : Pt) (d : V) (t : U) : (p.shift d).ev t = mv (p.ev t) d := by
  simp [Pt.ev,Pt.shift,mv]

theorem pt_eq {p q : Pt} (t : U) (h : p.eq q = true) : p.ev t = q.ev t := by
  obtain ⟨a,b⟩ := unand h
  exact Prod.ext (eq_of t a) (eq_of t b)

theorem pt_le {p q : Pt} (t : U) (h : p.le q = true) :
    (p.ev t).1 ≤ (q.ev t).1 ∧ (p.ev t).2 ≤ (q.ev t).2 := by
  obtain ⟨a,b⟩ := unand h
  exact ⟨le_of t a, le_of t b⟩

theorem out_of {p : Pt} {k : F} (t : U) {n : Nat} (e : k.ev t = n)
    (h : p.out k = true) : ¬ Board n (p.ev t) := by
  simp only [Pt.out,Bool.or_eq_true] at h
  simp only [Board,inside,Pt.ev]
  rcases h with ((a|a)|a)|a <;> have g := le_of t a <;> simp only [ev_lit,ev_add] at g <;> omega

structure Box where
  lo : Pt
  hi : Pt
  deriving Inhabited
def Box.has (b : Box) (t : U) (p : V) : Prop :=
  (b.lo.ev t).1 ≤ p.1 ∧ p.1 ≤ (b.hi.ev t).1 ∧ (b.lo.ev t).2 ≤ p.2 ∧ p.2 ≤ (b.hi.ev t).2
def Box.sub (b c : Box) := c.lo.le b.lo && b.hi.le c.hi
def Box.shift (b : Box) (d : V) : Box := ⟨b.lo.shift d,b.hi.shift d⟩
def Box.app (b : Box) (s : Subst) : Box := ⟨b.lo.app s,b.hi.app s⟩
def Box.safe (b : Box) (p : Pt) (k : F) : Bool :=
  let x := b.lo.x.sub p.x
  let a := p.x.sub b.hi.x
  let y := b.lo.y.sub p.y
  let c := p.y.sub b.hi.y
  k.le x || k.le a || k.le y || k.le c ||
  k.le (x.add y) || k.le (x.add c) || k.le (a.add y) || k.le (a.add c)
def Box.good (b : Box) (p : Pt) (k : F) :=
  b.lo.le b.hi && b.lo.valid k && b.hi.valid k && b.safe p k

@[simp] theorem app_has (b : Box) (s : Subst) (t : U) (p : V) :
    (b.app s).has t p ↔ b.has (s.ev t) p := by simp [Box.app,Box.has]
theorem shifted {b : Box} {t : U} {y : V} (d : V) (h : b.has t y) :
    (b.shift d).has t (mv y d) := by
  simp only [Box.has,Box.shift,pt_shift,mv] at *
  omega

theorem sub_of {b c : Box} {t : U} {y : V} (s : b.sub c = true) (h : b.has t y) :
    c.has t y := by
  obtain ⟨u,v⟩ := unand s
  have a := pt_le t u
  have e := pt_le t v
  unfold Box.has at *
  omega

theorem safe_of {b : Box} {p : Pt} {k : F} {t : U} {n : Nat} (e : k.ev t = n)
    {y : V} (s : b.safe p k = true) (h : b.has t y) : n ≤ dist (p.ev t) y := by
  simp only [Box.safe,Bool.or_eq_true] at s
  simp only [Box.has,dist,Pt.ev] at h ⊢
  rcases s with ((((((a|a)|a)|a)|a)|a)|a)|a <;>
    have g := le_of t a <;> simp only [ev_add,ev_sub] at g <;> omega

theorem good_of {b : Box} {p : Pt} {k : F} {t : U} {n : Nat} (e : k.ev t = n)
    (g : b.good p k = true) : Live n (p.ev t) (b.has t) := by
  simp only [Box.good,Bool.and_eq_true] at g
  have a := pt_le t g.1.1.1
  refine ⟨⟨b.lo.ev t,by unfold Box.has;omega⟩,fun y h => ⟨?_,safe_of e g.2 h⟩⟩
  have l := g.1.1.2
  have r := g.1.2
  simp only [Pt.valid,Bool.and_eq_true] at l r
  have l1 := le_of t l.1.1.1
  have l2 := le_of t l.1.1.2
  have r1 := le_of t r.1.2
  have r2 := le_of t r.2
  simp only [Board,inside,Box.has,Pt.ev,ev_lit,ev_shift,ev_add] at l1 l2 r1 r2 h ⊢
  omega

end Rect
