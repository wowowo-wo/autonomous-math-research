import Factory

namespace Cooling65.Packing
variable {L R : Track} {e r N : Nat} {xs : List Nat} {ys : List Ticket}
variable {s : Instance} {J : Plan}

def label (g : Grouping s J) (r : Nat) (ys : List Ticket) :=
  ∀ z∈ys, z.group<r → ∃ a, Used s J a ∧ g.g a=z.group ∧ s.len a=z.length

theorem ticketOrder (g : Grouping s J) (b : Best s J) (lab : label g r ys)
    (asc : ys.Pairwise (fun a b => a.length≤b.length)) : assignedOrder r 0 ys := by
  refine ⟨fun _ _ _ => Nat.zero_le _,?_⟩
  induction ys with
  | nil => simp
  | cons a ys ih =>
    obtain ⟨first,pw⟩ := List.pairwise_cons.mp asc
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih (fun z hz => lab z (by simp [hz])) pw⟩
    intro y hy ar yr
    obtain ⟨x,ux,gx,lx⟩ := lab a (by simp) ar
    obtain ⟨z,uz,gz,lz⟩ := lab y (by simp [hy]) yr
    have := first y hy
    by_cases gap : g.g z+4≤g.g x
    · have := lengths g b uz ux gap
      omega
    omega

theorem certifiedPlan (cap : r+xs.length+1≤N)
    (g : Grouping s J) (b : Best s J) (lab : label g r ys)
    (ascending : xs.Pairwise (· ≤ ·))
    (G : Store) (tr : Trace (factory L R e N) G r 0 (0,0))
    (input : ys.map Ticket.length=xs) (fit : Fits e r G ys) :
    solve L R e r N xs=true := by
  rw [solve_iff _ _ _ _ _ _ cap]
  subst xs
  exact ⟨G,tr,ys,rfl,ticketOrder g b lab (List.pairwise_map.mp ascending),fit⟩

-- Equivalent reference search, practical on tiny instances, without
-- materializing an entire dense table.
def search (L R : Track) (e r N : Nat) (xs : List Nat) :=
  online (factory L R e N) e r (r+xs.length+1) 0 (0,0) xs (fun _ => empty)

theorem search_eq (cap : r+xs.length+1≤N) :
    search L R e r N xs=solve L R e r N xs := by
  have eq := cell (all:=xs) e (factoryBound L R e N) (R:=r) (by omega)
    (initSafe (0,0) xs r cap (Nat.zero_le _) (Nat.zero_le _)) ⟨[],rfl⟩ (Nat.le_refl _)
  exact eq.symm

-- A concrete unit count: all table cells written, and the upper number of
-- old-layer lookup requests per cell, including failed choices.
def writes (M : Factory) (e r N : Nat) (xs : List Nat) : Nat → Nat
  | 0 => 0
  | n+1 => writes M e r N xs n +
      (fill M e r N xs (build M e r N xs n)).length

theorem writeCount (M : Factory) (e r N : Nat) (xs : List Nat) (n : Nat) :
    writes M e r N xs n = n*(N+1)^57 := by
  induction n with
  | zero => simp [writes]
  | succ n ih => rw [writes,ih,layerSize,Nat.succ_mul]

def candidates (M : Factory) (p : Pos) :=
  (M.options p).length + 1 + (List.finRange 4).length * (List.finRange 7).length

theorem requests (p : Pos) :
    candidates (factory L R e N) p ≤ (N+1)^4+29 := by
  have le : ((factory L R e N).options p).length ≤ (N+1)^4 :=
    Nat.le_trans (List.length_filterMap_le _ _) (Nat.le_of_eq List.length_range)
  unfold candidates
  simp only [List.length_finRange]; omega

theorem work (cap : r+xs.length+1≤N) (p : Pos) :
    let M := factory L R e N
    writes M e r N xs (r+xs.length+1) * candidates M p ≤ N*(N+1)^57*((N+1)^4+29) := by
  dsimp only
  rw [writeCount]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ cap) (requests p)

def plain (n : Nat) : Track where
  n := n
  rank := fun i => i+1
  cut1 := n
  cut2 := n
  ordered := by omega
  positive := by intro i _;omega
  strict := by intros;omega
  unit := by intros;rfl

#guard search (plain 1) (plain 0) 0 1 3 [1]
#guard !search (plain 2) (plain 0) 0 1 3 [1]
#guard search (plain 1) (plain 1) 0 2 4 [3]
#guard !search (plain 1) (plain 1) 0 2 4 [2]

#print axioms certifiedPlan
#print axioms work
#print axioms search_eq
end Cooling65.Packing

