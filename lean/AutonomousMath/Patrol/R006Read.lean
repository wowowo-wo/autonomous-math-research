import R006Verify
namespace Rect
structure Header where
  forms : Array F
  mach : Machine
  starts : Array Nat
  offsets : Array Nat
  deriving Inhabited

namespace Read
abbrev R := StateM Nat
def char (b : ByteArray) : R Nat := fun i => ((b[i]?.getD 0).toNat - 33, i+1)
def two (b : ByteArray) : R Nat := do
  let i ← char b
  let j ← char b
  return i*90+j
def many {α : Type} (n : Nat) (p : R α) : R (Array α) := do
  let mut a := Array.emptyWithCapacity n
  for _ in [0:n] do a := a.push (← p)
  return a
def frm (b : ByteArray) : R F := do
  return ⟨(↑(← two b) : Int)-200,(↑(← char b) : Int)-20,(↑(← char b) : Int)-20,(↑(← char b) : Int)-20⟩
def coord (b : ByteArray) (v : Array F) : R F := do
  return v[(← two b)]?.getD default
def segment (b : ByteArray) (v : Array F) : R Seg := do
  return ⟨(← char b)==1,← coord b v,← coord b v,← coord b v⟩
def region (b : ByteArray) (v : Array F) : R Region := do
  let k ← coord b v
  let p : Pt := ⟨← coord b v,← coord b v⟩
  let m : Mask := ⟨(← char b)==1,(← char b)==1,(← char b)==1⟩
  let a ← many (← char b) (do many (← char b) (segment b v))
  return ⟨k,p,m,a⟩
def four (b : ByteArray) : R Nat := do
  let t ← two b
  return t*8100+(← two b)
def header (b : ByteArray) : R Header := do
  let f ← many (← two b) (frm b)
  let A ← many (← two b) (region b f)
  let s ← many 12 (two b)
  let l ← many A.size (four b)
  return ⟨f,A,s,l⟩
def part (b : ByteArray) (v : Array F) : R Part := do
  let z ← two b
  let o ← if z%2 == 1 then do pure (some (← coord b v)) else pure none
  return ⟨z/10,(z%10)/2,o⟩
def parts (b : ByteArray) (v : Array F) : R (List Part) := do
  return (← many (← char b) (part b v)).toList
def hint (b : ByteArray) (v : Array F) (fam : Family) : R Hint := do
  let z ← char b
  let n := (fam[z]?.getD #[]).size
  return ⟨z,(← many n (parts b v)).toList⟩
def param (b : ByteArray) : R M := do
  let n ← char b
  return ⟨n/2,n%2⟩
def edge (b : ByteArray) (h : Header) (n : Nat) : R (Option Edge) := do
  let t ← char b
  if t==0 then return none
  let z ← two b
  let s : Subst := ⟨← param b,← param b,← param b⟩
  let guides ← many n (hint b h.forms (h.mach[z]?.getD default).fam)
  return some ⟨decide (t≥3),t%2==0,z,s,guides.toList⟩
def read (b : ByteArray) (h : Header) (i : Nat) (r : Region) : List (Option Edge) :=
  ((many (casesOf r.mask).length (edge b h r.fam.size)).run (h.offsets[i]?.getD 0)).1.toList

end Read

def Header.check (h : Header) (b : ByteArray) (i : Nat) : Bool :=
  match h.mach[i]? with
  | none => false
  | some r => validated h.mach r (Read.read b h i r)

def initial (i : Nat) : F := ⟨i+2,0,0,if i≥10 then 2 else 0⟩
def Header.start (h : Header) (i : Nat) : Bool :=
  match h.mach[h.starts[i]?.getD 0]? with
  | none => false
  | some r => r.k.eq (initial i) && r.p.eq ⟨F.lit 0,F.lit 0⟩

def Header.all (h : Header) (b : ByteArray) : Bool :=
  (List.range 12).all h.start && (List.range h.mach.size).all (h.check b)
end Rect
