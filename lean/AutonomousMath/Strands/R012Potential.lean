import R012Trace
namespace Strand
open Cell
abbrev Test := V × V → Bool
def lock (dir : Bool) : Test := fun e =>
   decide (e.1.last = if dir then L else R)
def repeatable : Test := fun (u,v) => belt.any fun e => decide (e = (u.cut,v.cut))
def gain (dir : Bool) (u : V) : Int := if dir then move u.last else -move u.last

structure Cert where
 special : V → Bool
 value : V → Int

def certify (g : G) (dir : Bool) (goal : Test) (c : Cert) : Bool :=
 g.all fun (u,v) => decide (c.special u = c.special v) &&
   if c.special u then goal (u,v)
   else decide (gain dir u + c.value v ≤ c.value u)

def search (g : G) (dir : Bool) (goal : Test) : Cert := Id.run do
 let rank := ranks g
 let mut bad : Std.HashSet Nat := {}
 for e in g do
   if !goal e then bad := bad.insert (rank.getD e.1 0)
 let ok := fun v => !bad.contains (rank.getD v 0)
 let edges := g.filter fun e => !ok e.1
 let mut h : Map Int := {}
 for _ in [0:128] do
   let mut changed := false
   for (u,v) in edges do
     let x := gain dir u + h.getD v 0
     if x > h.getD u 0 then
       h := h.insert u x
       changed := true
   if !changed then break
 return ⟨ok,fun i => h.getD i 0⟩

def check (g : G) (dir : Bool) (goal : Test) :=
 certify g dir goal (search g dir goal)

def boundary (r k : Nat) := Iter r (prune (base r)) k
def screen (r k : Nat) (dir : Bool) :=
 check (boundary r k) dir (lock dir)

variable {p r i : Nat} {D : Edge r p} {g : G}
theorem Trace.positive (T : Trace D i g) (dir : Bool) (goal : Test)
    (tested : check g dir goal)
    (drift : 0 < total (fun t => gain dir (T.v t)) 0 p) :
    ∀ t, goal (T.v t,T.v (t+1)) := by
 let c := search g dir goal
 have ok : ∀ t, c.special (T.v t) = c.special (T.v (t+1)) ∧
     (if c.special (T.v t) then goal (T.v t,T.v (t+1))
     else decide (gain dir (T.v t) + c.value (T.v (t+1)) ≤ c.value (T.v t))) = true := by
   intro t
   have h := List.all_eq_true.mp (show certify g dir goal c from tested) _ (T.edge t)
   exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp h).1,(Bool.and_eq_true_iff.mp h).2⟩
 have const : ∀ t, c.special (T.v t) = c.special (T.v 0) := by
   intro t; induction t with
   | zero => rfl
   | succ t ih => exact (ok t).1.symm.trans ih
 cases h : c.special (T.v 0) with
 | true =>
   intro t
   have hv := (ok t).2
   simpa [const t,h] using hv
 | false =>
   have bound : ∀ n, total (fun t => gain dir (T.v t)) 0 n +
       c.value (T.v n) ≤ c.value (T.v 0) := by
     intro n; induction n with
     | zero => simp [total]
     | succ n ih =>
       have hv := (ok n).2
       rw [const n,h] at hv
       have hh : gain dir (T.v n) + c.value (T.v (n+1)) ≤ c.value (T.v n) :=
         of_decide_eq_true hv
       rw [total, Nat.zero_add]; omega
   have hb := bound p
   rw [show T.v p = T.v 0 by simpa using T.cycle 0] at hb
   omega
end Strand
