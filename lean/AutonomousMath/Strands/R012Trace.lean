import R012Graph
namespace Strand
open Cell
variable {p r : Nat}
structure Trace (D : Edge r p) (i : Nat) (g : G) where
 v : Nat → V
 cycle : Per p v
 last : ∀ t, (v t).last = D.row t 0
 first : ∀ t, (v t).first = D.row t i
 edge : ∀ t, (v t,v (t+1)) ∈ g

theorem fixed {f : Nat → Nat} (hp : 0 < p) (per : Per p f)
    (mono : ∀ t, f t ≤ f (t+1)) (t : Nat) : f t = f (t+1) := by
 have aux : ∀ n, f (t+1) ≤ f (t+1+n) := by
   intro n; induction n with
   | zero => exact Nat.le_refl _
   | succ n ih => exact Nat.le_trans ih (mono _)
 have h := aux (p-1)
 rw [show t+1+(p-1)=t+p by omega, per] at h
 exact Nat.le_antisymm (mono _) h

variable {D : Edge r p} {i : Nat} {g : G}
def Trace.pruned (T : Trace D i g) (hp : 0 < p) : Trace D i (prune g) where
 v := T.v
 cycle := T.cycle
 last := T.last
 first := T.first
 edge := by
   intro t; unfold prune; dsimp only
   split
   · rename_i h
     let f := fun t => (ranks g).getD (T.v t) 0
     have cyc : Per p f := by intro t; dsimp [f]; rw [T.cycle t]
     have inc : ∀ u, f u ≤ f (u+1) := by
       intro u; exact of_decide_eq_true (List.all_eq_true.mp h _ (T.edge u))
     exact List.mem_filter.mpr ⟨T.edge t,decide_eq_true (fixed hp cyc inc t)⟩
   · exact T.edge t

def start (D : Edge r p) : Trace D 0 (base r) where
 v := fun t => seed (D.row t 0)
 cycle := by intro t; exact congrArg seed (D.per 0 t)
 last := fun _ => rfl
 first := fun _ => rfl
 edge := by
   intro t; unfold base
   apply pairs_mem
   exact decide_eq_true ⟨D.last t,D.last _,D.endStep t⟩

def Trace.grow (T : Trace D i g) : Trace D (i+1) (lift r g) where
 v := fun t => (T.v t).add (D.row t (i+1))
 cycle := by intro t; dsimp only; rw [T.cycle t, show D.row (t+p) (i+1) = D.row t (i+1) from D.per (i+1) t]
 last := T.last
 first := fun _ => rfl
 edge := by
   intro t; unfold lift
   refine List.mem_flatMap.mpr ⟨_,T.edge t,?_⟩
   dsimp only
   apply pairs_mem
   rw [T.first, T.first, T.last]
   refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true (D.step t i),?_⟩
   cases h : right (D.row t 0) with
   | true => simp
   | false =>
     have he := D.step t (i+1)
     simp [h] at he
     exact List.any_eq_true.mpr ⟨_,covered _,decide_eq_true he⟩

def Trace.iterate (T : Trace D i g) (hp : 0 < p) :
    (k : Nat) → Trace D (i+k) (Iter r g k)
 | 0 => T
 | k+1 => ((T.iterate hp k).grow).pruned hp

def Trace.cut (T : Trace D i g)
    (ok : g.all (fun (u,v) => belt.any fun e => decide (e = (u.cut,v.cut)))) :
    Trace D i belt where
 v := fun t => (T.v t).cut
 cycle := fun t => congrArg V.cut (T.cycle t)
 first := T.first
 last := T.last
 edge := by
   intro t
   obtain ⟨e,h,he⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok _ (T.edge t))
   exact of_decide_eq_true he ▸ h

theorem endless {E78 : Edge 78 p} (T : Trace E78 i belt) (hp : 0 < p) : False := by
 have dup : ∀ n : Nat, Nonempty (Trace E78 (i+16*n) belt) := by
   intro n
   induction n with
   | zero => simpa using (show Nonempty (Trace E78 i belt) from ⟨T⟩)
   | succ n ih =>
     obtain ⟨u⟩ := ih
     rw [Nat.mul_succ,←Nat.add_assoc]
     exact ⟨(u.iterate hp 16).cut copies⟩
 obtain ⟨a,ha⟩ := E78.bound 0
 obtain ⟨b,hb⟩ := E78.bound 1
 obtain ⟨u⟩ := dup (a+b)
 have hh : ∀ e ∈ belt, ¬ (e.1.first = E ∧ e.2.first = E) := by
   simp [belt]
 apply hh _ (u.edge 0)
 exact ⟨(u.first 0).trans (ha _ (by omega)),(u.first 1).trans (hb _ (by omega))⟩
end Strand
