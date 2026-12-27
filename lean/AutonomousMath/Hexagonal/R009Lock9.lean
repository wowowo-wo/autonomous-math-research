import R009Halo9
namespace Hex.Bands
open Tree
variable {a b : Tree}
theorem fitting (g : (merge a b).Built) (m : (merge a b).mass=32)
    {z : V} (hz : z ∈ b.cells) {c : Tree} (e : c ∈ a.kids)
    {i : D} (d : sub c.root a.root = off i) :
    ∀ x ∈ layer c, sub x a.root ∈ slots (sub b.root a.root) (sub z a.root) (off i) := by
  intro x hx
  rw [← d]
  obtain ⟨u,v⟩ := escape g m e hx
  refine accessible (layerAdj (child g.1.1 e).1 hx) u v ?_
  intro eq
  exact (List.nodup_append.mp g.2).2.2 z hz x
    ((kidSub e).subset ((layerSub c).subset hx)) eq.symm

theorem rowSlots {L S : List V} {p : V} (r : p.2=3)
    (h : ∀ x ∈ L, sub x p ∈ S) :
    ∀ x ∈ L.filter eligible, sub x p ∈ rising S := by
  intro x hx
  obtain ⟨e,f⟩ := List.mem_filter.mp hx
  apply List.mem_filter.mpr
  refine ⟨h x e,?_⟩
  simp [eligible] at f
  change decide (x.2-p.2 < 0) = true
  rw [decide_eq_true_eq];omega

theorem joinSlots {L R S T : List V} {p : V} (nd : (L++R).Nodup)
    (h : ∀ x ∈ L, sub x p ∈ S) (k : ∀ x ∈ R, sub x p ∈ T) :
    L.length + R.length ≤ (S++T).eraseDups.length := by
  rw [← List.length_append]
  apply count (p:=p) nd
  intro x hx
  apply List.mem_eraseDups.mpr
  exact List.mem_append.mpr ((List.mem_append.mp hx).imp (h x) (k x))

theorem blocked (g : (merge a b).Built) (m : (merge a b).mass=32)
    (ra : a.root.2=3) (rb : b.root.2=4) {z : V} (hz : z ∈ b.cells)
    (lock : block a.root b.root z) : a.cells.countP high ≤ 7 := by
  apply Nat.le_of_not_gt
  intro full
  obtain ⟨i,j,eq,pa,_,_,ma,_,_,da,_⟩ := splitLarge g (by omega)
  cases eq
  obtain ⟨len,cleanH⟩ := exactHalo pa ma da ra full
  obtain ⟨u,v,w,f,e,mu,mv,mw,mf⟩ := halfChildren pa (by omega) da
  have eu : u ∈ a.kids := by simp [e]
  have ev : v ∈ a.kids := by simp [e]
  have ew : w ∈ a.kids := by simp [e]
  have totalA := total a
  simp only [e,wt,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil] at totalA
  have du : 3 ≤ u.degree := by
    by_cases d : u.degree ≤ 2
    · have := low_degree (child pa.1 eu).1 d;omega
    omega
  have dv : 2 ≤ v.degree := by
    by_cases d : v.degree ≤ 1
    · have := low_degree (child pa.1 ev).1 d;omega
    omega
  have dw : 1 ≤ w.degree := by
    by_cases d : w.degree ≤ 0
    · have := low_degree (child pa.1 ew).1 d;omega
    omega
  simp only [halo,e,List.flatMap_cons,List.flatMap_nil,List.length_append,
    star_len,List.length_nil,List.length_singleton] at len
  have eu2 := need8 pa.1 ra cleanH eu (by omega) (by omega)
  have ev1 := need4 pa.1 ra cleanH ev mv (by omega)
  have nh := (layersSub a).nodup_iff.mpr (List.Nodup.sublist (halo_sub a) pa.2)
  have n := (List.nodup_append.mp nh).1
  simp only [e,List.flatMap_cons,List.flatMap_nil,← List.append_assoc] at n
  have nd := (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp n).1).1).1
  have nu := (List.nodup_append.mp nd).1
  have nv := (List.nodup_append.mp nd).2.1
  obtain ⟨i,hi⟩ := direction (child pa.1 eu).2
  obtain ⟨j,hj⟩ := direction (child pa.1 ev).2
  have fu := fitting g m hz eu hi
  have fv := fitting g m hz ev hj
  have a1 := count nu fu
  have a2 := count nv fv
  have a3 := count (List.Nodup.sublist (List.filter_sublist (p:=eligible)) nu) (rowSlots ra fu)
  have a4 := joinSlots (List.Nodup.sublist
    ((List.Sublist.refl _).append (List.filter_sublist (p:=eligible))) nd) fu (rowSlots ra fv)
  have a5 := joinSlots nd fu fv
  have s : check (sub b.root a.root) (sub z a.root) := by
    rcases lock with ⟨u,v,w⟩|⟨u,v,w⟩
    · rw [show sub b.root a.root = (0,1) by apply Prod.ext <;> simp [sub] <;> omega,
          show sub z a.root = (2,-1) by apply Prod.ext <;> simp [sub] <;> omega]
      exact screen.1
    · rw [show sub b.root a.root = (-1,1) by apply Prod.ext <;> simp [sub] <;> omega,
          show sub z a.root = (-1,-1) by apply Prod.ext <;> simp [sub] <;> omega]
      exact screen.2
  have r := s i j
  have lu : (layer u).length = u.degree := List.length_map _
  have lv : (layer v).length = v.degree := List.length_map _
  dsimp only at r
  omega
#print axioms blocked

theorem diagonalSharp (g : (merge a b).Built) (m : (merge a b).mass=32)
    (ra : a.root.2=3) (rb : b.root.2=4) :
    (merge a b).cells.countP high + (merge a b).cells.countP (onRow 8) ≤ 9 := by
  have rev := swap g m
  have mr : (merge b a).mass=32 := by rw [merge_mass] at m ⊢; omega
  obtain ⟨y,ex⟩ := yBound rev mr ra rb
  obtain ⟨i,j,eq,pa,_,_,ma,_,_,da,_⟩ := splitLarge g (by omega)
  cases eq
  have x := mid_bound pa (by omega) (by omega) da (.inl ra)
  simp [ra] at x
  have f := (lowerRow pa.2 (reaches pa.1 (by omega)) (by omega)).1
  simp only [cells,List.countP_append]
  by_cases h : 2 ≤ b.cells.countP high + b.cells.countP (onRow 8)
  · obtain ⟨z,hz,zz⟩ := ex h
    have := blocked g m ra rb hz zz
    omega
  omega
#print axioms diagonalSharp
end Hex.Bands
