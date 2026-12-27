import Std
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
/- A bag is a list of grain positions on Z^2. The ledger retains all credits
   and all firings. No cutoff, boundary sinks, or ban on repeat topplings. -/
namespace Cross
abbrev P := Int × Int
abbrev Bag := List P
def dirs (c : Nat) : Bag :=
  let ns : Bag := [(-1,1),(1,1),(1,-1),(-1,-1),(-1,0),(0,1),(1,0),(0,-1)]
  ns.zipIdx.filterMap fun (d,i) => if c.testBit i then some d else none

structure Ledger where
  grains : Bag
  used : Bag

def active (D : Bag) (u : Ledger) : Bag :=
  u.grains.eraseDups.filter fun p =>
    decide (D.length * (u.used.count p + 1) ≤ u.grains.count p)

/-- Even outside the enumerated support, the firing test is exact. -/
theorem active_iff (D : Bag) (hd : 0 < D.length) (u : Ledger) (p : P) :
    p ∈ active D u ↔ D.length * (u.used.count p + 1) ≤ u.grains.count p := by
  simp only [active, List.mem_filter, List.mem_eraseDups, decide_eq_true_eq]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  exact List.count_pos_iff.mp (Nat.lt_of_lt_of_le
    (Nat.mul_pos hd (Nat.succ_pos _)) h)

def advance (D : Bag) (u : Ledger) (f : Bag) : Ledger :=
  ⟨u.grains ++ f.flatMap (fun p => D.map fun d => (p.1+d.1, p.2+d.2)), f ++ u.used⟩

structure Gate where
  code : Nat
  xmax : Int
  ymax : Int
  T : Nat
  base : Bag
  n : P
  s : P
  w : P
  e : P

def inside (g : Gate) (p : P) : Bool :=
  0 ≤ p.1 && p.1 ≤ g.xmax && 0 ≤ p.2 && p.2 ≤ g.ymax

def goodRun (g : Gate) (vert : Bool) (input output : P) : Bool :=
  let D := dirs g.code
  let rec loop (u : Ledger) (remaining : Nat) : Bool :=
    let f := active D u
    (f.all fun p => inside g p &&
        (if vert then 0 < p.1 && p.1 < g.xmax else 0 < p.2 && p.2 < g.ymax)) &&
    match remaining with
    | 0 => f.contains output
    | r+1 => !(f.contains output) && loop (advance D u f) r
  loop ⟨input :: g.base, []⟩ g.T

def good (g : Gate) : Bool :=
  let D := dirs g.code
  0 < D.length && 0 < g.T &&
  g.n.2 == 0 && g.s.2 == g.ymax &&
  ((g.w.1 == 0 && g.e.1 == g.xmax) || (g.e.1 == 0 && g.w.1 == g.xmax)) &&
  ([g.n,g.s].all fun p => 0 < p.1 && p.1 < g.xmax) &&
  ([g.w,g.e].all fun p => 0 < p.2 && p.2 < g.ymax) &&
  (g.base.all fun p => inside g p && g.base.count p < D.length) &&
  goodRun g true g.n g.s && goodRun g false g.w g.e

#print axioms active_iff
end Cross


namespace Cross

def g99 : Gate :=
  ⟨99, 6, 6, 6,
      List.replicate 3 (4,0) ++
      List.replicate 3 (0,1) ++
      List.replicate 3 (4,1) ++
      List.replicate 3 (1,2) ++
      List.replicate 3 (3,2) ++
      List.replicate 3 (4,2) ++
      List.replicate 3 (2,3) ++
      List.replicate 2 (3,3) ++
      List.replicate 2 (2,4) ++
      List.replicate 3 (3,4) ++
      List.replicate 3 (1,5) ++
      List.replicate 3 (4,5) ++
      List.replicate 3 (5,5) ++
      List.replicate 3 (6,5) ++
      List.replicate 3 (1,6),
      (4, 0), (1, 6), (0, 1), (6, 5)⟩
theorem g99_verified : good g99 = true := by decide +kernel
#print axioms g99_verified

def g103 : Gate :=
  ⟨103, 6, 6, 6,
      List.replicate 4 (4,0) ++
      List.replicate 4 (0,1) ++
      List.replicate 4 (4,1) ++
      List.replicate 4 (1,2) ++
      List.replicate 4 (3,2) ++
      List.replicate 4 (4,2) ++
      List.replicate 4 (2,3) ++
      List.replicate 3 (3,3) ++
      List.replicate 3 (2,4) ++
      List.replicate 4 (3,4) ++
      List.replicate 4 (1,5) ++
      List.replicate 4 (4,5) ++
      List.replicate 4 (5,5) ++
      List.replicate 4 (6,5) ++
      List.replicate 4 (1,6),
      (4, 0), (1, 6), (0, 1), (6, 5)⟩
theorem g103_verified : good g103 = true := by decide +kernel
#print axioms g103_verified

def g227 : Gate :=
  ⟨227, 6, 6, 6,
      List.replicate 4 (4,0) ++
      List.replicate 4 (0,1) ++
      List.replicate 4 (4,1) ++
      List.replicate 4 (1,2) ++
      List.replicate 4 (3,2) ++
      List.replicate 4 (4,2) ++
      List.replicate 4 (2,3) ++
      List.replicate 3 (3,3) ++
      List.replicate 3 (2,4) ++
      List.replicate 4 (3,4) ++
      List.replicate 4 (1,5) ++
      List.replicate 4 (4,5) ++
      List.replicate 4 (5,5) ++
      List.replicate 4 (6,5) ++
      List.replicate 4 (1,6),
      (4, 0), (1, 6), (0, 1), (6, 5)⟩
theorem g227_verified : good g227 = true := by decide +kernel
#print axioms g227_verified

def g163 : Gate :=
  ⟨163, 6, 8, 8,
      List.replicate 3 (5,0) ++
      List.replicate 3 (0,1) ++
      List.replicate 3 (1,1) ++
      List.replicate 3 (5,1) ++
      List.replicate 3 (1,2) ++
      List.replicate 3 (2,2) ++
      List.replicate 3 (5,2) ++
      List.replicate 3 (3,3) ++
      List.replicate 3 (5,3) ++
      List.replicate 3 (3,4) ++
      List.replicate 3 (4,4) ++
      List.replicate 3 (3,5) ++
      List.replicate 2 (4,5) ++
      List.replicate 3 (2,6) ++
      List.replicate 3 (5,6) ++
      List.replicate 3 (2,7) ++
      List.replicate 3 (6,7) ++
      List.replicate 3 (2,8),
      (5, 0), (2, 8), (0, 1), (6, 7)⟩
theorem g163_verified : good g163 = true := by decide +kernel
#print axioms g163_verified

def g115 : Gate :=
  ⟨115, 7, 9, 9,
      List.replicate 4 (5,0) ++
      List.replicate 4 (0,1) ++
      List.replicate 4 (1,1) ++
      List.replicate 4 (2,1) ++
      List.replicate 4 (5,1) ++
      List.replicate 4 (6,1) ++
      List.replicate 4 (2,2) ++
      List.replicate 3 (3,2) ++
      List.replicate 3 (5,2) ++
      List.replicate 2 (3,3) ++
      List.replicate 4 (4,3) ++
      List.replicate 4 (3,4) ++
      List.replicate 2 (4,4) ++
      List.replicate 4 (2,5) ++
      List.replicate 4 (5,5) ++
      List.replicate 4 (6,5) ++
      List.replicate 4 (7,5) ++
      List.replicate 4 (2,6) ++
      List.replicate 4 (2,7) ++
      List.replicate 4 (2,8) ++
      List.replicate 4 (2,9),
      (5, 0), (2, 9), (0, 1), (7, 5)⟩
theorem g115_verified : good g115 = true := by decide +kernel
#print axioms g115_verified

def g119 : Gate :=
  ⟨119, 7, 9, 9,
      List.replicate 5 (5,0) ++
      List.replicate 5 (0,1) ++
      List.replicate 5 (1,1) ++
      List.replicate 5 (2,1) ++
      List.replicate 5 (5,1) ++
      List.replicate 5 (6,1) ++
      List.replicate 5 (2,2) ++
      List.replicate 4 (3,2) ++
      List.replicate 4 (5,2) ++
      List.replicate 3 (3,3) ++
      List.replicate 5 (4,3) ++
      List.replicate 5 (3,4) ++
      List.replicate 3 (4,4) ++
      List.replicate 5 (2,5) ++
      List.replicate 5 (5,5) ++
      List.replicate 5 (6,5) ++
      List.replicate 5 (7,5) ++
      List.replicate 5 (2,6) ++
      List.replicate 5 (2,7) ++
      List.replicate 5 (2,8) ++
      List.replicate 5 (2,9),
      (5, 0), (2, 9), (0, 1), (7, 5)⟩
theorem g119_verified : good g119 = true := by decide +kernel
#print axioms g119_verified

def g243 : Gate :=
  ⟨243, 7, 9, 9,
      List.replicate 5 (5,0) ++
      List.replicate 5 (0,1) ++
      List.replicate 5 (1,1) ++
      List.replicate 5 (2,1) ++
      List.replicate 5 (5,1) ++
      List.replicate 5 (6,1) ++
      List.replicate 5 (2,2) ++
      List.replicate 4 (3,2) ++
      List.replicate 4 (5,2) ++
      List.replicate 3 (3,3) ++
      List.replicate 5 (4,3) ++
      List.replicate 5 (3,4) ++
      List.replicate 3 (4,4) ++
      List.replicate 5 (2,5) ++
      List.replicate 5 (5,5) ++
      List.replicate 5 (6,5) ++
      List.replicate 5 (7,5) ++
      List.replicate 5 (2,6) ++
      List.replicate 5 (2,7) ++
      List.replicate 5 (2,8) ++
      List.replicate 5 (2,9),
      (5, 0), (2, 9), (0, 1), (7, 5)⟩
theorem g243_verified : good g243 = true := by decide +kernel
#print axioms g243_verified

def g247 : Gate :=
  ⟨247, 7, 9, 9,
      List.replicate 6 (5,0) ++
      List.replicate 6 (0,1) ++
      List.replicate 6 (1,1) ++
      List.replicate 6 (2,1) ++
      List.replicate 6 (5,1) ++
      List.replicate 6 (6,1) ++
      List.replicate 6 (2,2) ++
      List.replicate 5 (3,2) ++
      List.replicate 5 (5,2) ++
      List.replicate 4 (3,3) ++
      List.replicate 6 (4,3) ++
      List.replicate 6 (3,4) ++
      List.replicate 4 (4,4) ++
      List.replicate 6 (2,5) ++
      List.replicate 6 (5,5) ++
      List.replicate 6 (6,5) ++
      List.replicate 6 (7,5) ++
      List.replicate 6 (2,6) ++
      List.replicate 6 (2,7) ++
      List.replicate 6 (2,8) ++
      List.replicate 6 (2,9),
      (5, 0), (2, 9), (0, 1), (7, 5)⟩
theorem g247_verified : good g247 = true := by decide +kernel
#print axioms g247_verified

def g255 : Gate :=
  ⟨255, 7, 9, 9,
      List.replicate 7 (5,0) ++
      List.replicate 7 (0,1) ++
      List.replicate 7 (1,1) ++
      List.replicate 7 (2,1) ++
      List.replicate 7 (5,1) ++
      List.replicate 7 (6,1) ++
      List.replicate 7 (2,2) ++
      List.replicate 6 (3,2) ++
      List.replicate 6 (5,2) ++
      List.replicate 5 (3,3) ++
      List.replicate 7 (4,3) ++
      List.replicate 7 (3,4) ++
      List.replicate 5 (4,4) ++
      List.replicate 7 (2,5) ++
      List.replicate 7 (5,5) ++
      List.replicate 7 (6,5) ++
      List.replicate 7 (7,5) ++
      List.replicate 7 (2,6) ++
      List.replicate 7 (2,7) ++
      List.replicate 7 (2,8) ++
      List.replicate 7 (2,9),
      (5, 0), (2, 9), (0, 1), (7, 5)⟩
theorem g255_verified : good g255 = true := by decide +kernel
#print axioms g255_verified

end Cross
