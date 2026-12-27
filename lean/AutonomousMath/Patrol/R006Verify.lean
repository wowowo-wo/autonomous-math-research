import R006Affine
namespace Rect
/-- Axis-aligned segment. When 'hor', the first coordinate varies. -/
structure Seg where
  hor : Bool
  f : F
  l : F
  h : F
  deriving Inhabited
def Seg.box (s : Seg) : Box :=
  if s.hor then ⟨⟨s.l,s.f⟩,⟨s.h,s.f⟩⟩ else ⟨⟨s.f,s.l⟩,⟨s.f,s.h⟩⟩
def Seg.app (s : Seg) (m : Subst) : Seg := ⟨s.hor,s.f.app m,s.l.app m,s.h.app m⟩
def Seg.turn (s : Seg) (k : F) (flip swap : Bool) : Seg :=
  let M := (k.add k).shift (-1)
  let a := if swap then !s.hor else s.hor
  if flip then
    if s.hor then ⟨a,M.sub s.f,s.l,s.h⟩ else ⟨a,s.f,M.sub s.h,M.sub s.l⟩
  else ⟨a,s.f,s.l,s.h⟩
def Pt.turn (p : Pt) (k : F) (flip swap : Bool) : Pt :=
  let v := if flip then ((k.add k).shift (-1)).sub p.y else p.y
  if swap then ⟨v,p.x⟩ else ⟨p.x,v⟩
def delta : Nat → V
  | 1 => (-1,0)
  | 2 => (1,0)
  | 3 => (0,-1)
  | 4 => (0,1)
  | _ => (0,0)
abbrev Row := Array Seg
abbrev Family := Array Row

structure Part where
  idx : Nat
  dir : Nat
  cut : Option F
  deriving Inhabited
def Part.check (z : Part) (source : Array Box) (q : Pt) (k : F) (seg : Seg) : Bool :=
  let b := seg.box.shift (delta z.dir)
  match source[z.idx]? with
  | none => false
  | some orig => b.sub orig && b.safe q k

def pieces (source : Array Box) (q : Pt) (k : F) (s : Seg) : List Part → Bool
  | [] => false
  | z::zs =>
    match z.cut with
    | none => z.check source q k s
    | some c => z.check source q k {s with h := c} &&
      pieces source q k {s with l := c.shift 1} zs

def pairs {α β} (f : α → β → Bool) : List α → List β → Bool
  | [], _ => true
  | _::_, [] => false
  | a::as, b::bs => f a b && pairs f as bs

structure Hint where
  idx : Nat
  parts : List (List Part)
  deriving Inhabited

structure Edge where
  flip : Bool
  swap : Bool
  idx : Nat
  subst : Subst
  guides : List Hint
  deriving Inhabited
structure Mask where
  x : Bool
  y : Bool
  z : Bool
  deriving Inhabited
def choices : Bool → List M
  | false => [⟨0,1⟩]
  | true => [⟨0,0⟩,⟨1,1⟩]
def masks (m : Mask) : List Subst :=
  (choices m.x).flatMap fun x => (choices m.y).flatMap fun y =>
    (choices m.z).map fun z => ⟨x,y,z⟩
def moves := [1,2,3,4]
def casesOf (m : Mask) : List (Subst × Nat) :=
  (masks m).flatMap fun u => moves.map fun d => (u,d)
structure Region where
  k : F
  p : Pt
  mask : Mask
  fam : Family
  deriving Inhabited
abbrev Machine := Array Region

def link (q : Pt) (k : F) (σ : Subst) (e : Edge) (next : Family)
    (source : Row) (h : Hint) : Bool :=
  match next[h.idx]? with
  | none => false
  | some target =>
    let b := source.map fun z => z.box.app σ
    pairs (fun s parts => pieces b q k ((s.app e.subst).turn k e.flip e.swap) parts)
      target.toList h.parts

def transition (A : Machine) (r : Region) (src : Subst × Nat) (data : Option Edge) : Bool :=
  let k := r.k.app src.1
  let q := (r.p.app src.1).shift (delta src.2)
  match data with
  | none => q.out k
  | some e =>
    match A[e.idx]? with
    | none => false
    | some j =>
      (j.k.app e.subst).eq k &&
      ((j.p.app e.subst).turn k e.flip e.swap).eq q &&
      pairs (link q k src.1 e j.fam) r.fam.toList e.guides

def validated (A : Machine) (r : Region) (edges : List (Option Edge)) : Bool :=
  !r.fam.isEmpty && r.fam.all (fun l => !l.isEmpty && l.all (fun s => s.box.good r.p r.k)) &&
    pairs (transition A r) (casesOf r.mask) edges
end Rect
