import R012Core66
namespace Strand
open Cell
structure V where
 last : Cell
 first : Cell
 code : Nat
 deriving Inhabited, BEq, Hashable, Repr, DecidableEq

abbrev G := List (V × V)
def V.add (u : V) (x : Cell) : V := ⟨u.last,x,6*u.code+u.first.ctorIdx⟩
def seed (x : Cell) : V := ⟨x,x,0⟩
def pairs (p : Cell → Cell → Bool) (f : Cell → Cell → V × V) : G :=
 cells.flatMap fun x => (cells.filter (p x)).map (f x)
theorem pairs_mem {p : Cell → Cell → Bool} {f : Cell → Cell → V × V} (x y : Cell)
    (h : p x y) : f x y ∈ pairs p f := by
 exact List.mem_flatMap.mpr ⟨x,covered x,List.mem_map.mpr
   ⟨y,List.mem_filter.mpr ⟨covered y,h⟩,rfl⟩⟩

def base (r : Nat) : G :=
 pairs (fun x y => decide (x ≠ E ∧ y ≠ E ∧
   next r x E = some (if right x then y else E))) (fun x y => (seed x,seed y))

def lift (r : Nat) (g : G) : G :=
 g.flatMap fun (u,v) =>
   pairs (fun x y => decide (next r x u.first =
       some (if right u.last then y else v.first)) && (right u.last || cells.any (fun z => decide (next r z x = some y)))) (fun x y => (u.add x,v.add y))

abbrev Map (α : Type) := Std.HashMap V α
def graph (g : G) : Map (List V) :=
 g.foldl (fun h (u,v) => h.insert u (v::h.getD u [])) {}
def invert (g : G) := graph (g.map Prod.swap)

-- Finishing order from an explicit DFS stack. This procedure is untrusted.
def order (g : G) : List V := Id.run do
 let adj := graph g
 let mut seen : Std.HashSet V := {}
 let mut out : List V := []
 let mut todo := g.map (fun e => (e.1,false))
 for _ in [0:4*g.length+1] do
   match todo with
   | [] => break
   | (u,b)::rest =>
     todo := rest
     if b then out := u::out
     else if !seen.contains u then
       seen := seen.insert u
       todo := (u,true)::todo
       for v in adj.getD u [] do
         todo := (v,false)::todo
 return out

def ranks (g : G) : Map Nat := Id.run do
 let adj := invert g
 let mut result : Map Nat := {}
 let mut todo := order g
 let mut stack : List V := []
 let mut rank := 0
 for _ in [0:5*g.length+1] do
   match stack with
   | [] =>
     match todo with
     | [] => break
     | x::xs =>
       todo := xs
       stack := [x]
       rank := rank+1
   | u::us =>
     stack := us
     if !result.contains u then
       result := result.insert u rank
       stack := adj.getD u [] ++ stack
 return result

def prune (g : G) : G :=
 let m := ranks g
 if g.all (fun (a,b) => decide (m.getD a 0 ≤ m.getD b 0)) then
   g.filter (fun (a,b) => decide (m.getD a 0 = m.getD b 0))
 else g

def Iter (r : Nat) (g : G) : Nat → G
 | 0 => g
 | k+1 => prune (lift r (Iter r g k))

def Counts (r : Nat) (k : Nat) := (Iter r (prune (base r)) k).length
end Strand

namespace Strand
open Cell
def V.cut (u : V) : V := {u with code := 0}
abbrev belt : G :=
 let a : V := ⟨B,A,0⟩
 let b : V := ⟨R,B,0⟩
 let c : V := ⟨A,R,0⟩
 let d : V := ⟨B,E,0⟩
 let e : V := ⟨R,L,0⟩
 let f : V := ⟨A,E,0⟩
 let g : V := ⟨L,R,0⟩
 [(a,b),(b,c),(c,d),(d,e),(e,f),(f,g),(g,a)]

def copyOK (k : Nat) := (Iter 78 belt k).all fun (u,v) =>
  belt.any fun e => decide (e = (u.cut,v.cut))
theorem copies : copyOK 16 = true := by native_decide
end Strand
