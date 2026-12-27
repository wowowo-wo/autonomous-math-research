import OrderGap65
namespace Cooling65.Packing

variable {S : Spider} {h : Nat} {b : Book S h} {J : Plan}

theorem sortedIds65 (b : Book S h) : ∃ ids : List Nat,
    ids.Perm (others65 b) ∧ ids.map S.len=lengths65 b := by
  let cmp := fun i j => decide (S.len i≤S.len j)
  let ids := (others65 b).mergeSort cmp
  have p : ids.Perm (others65 b) := List.mergeSort_perm _ _
  have q : ids.Pairwise (fun i j => cmp i j=true) := by
    apply List.pairwise_mergeSort
    · intro i j k;simp [cmp];omega
    intro i j;simp [cmp];omega
  refine ⟨ids,p,(sortedEq65 (p.map S.len).symm ?_).symm⟩
  apply List.pairwise_map.mpr
  simpa [cmp] using q

noncomputable def tag65 (C : Cuts b.problem J) (task : Nat → Fin 7) (a : Nat) : Ticket :=
  ⟨S.len a,if (J a).l.w+(J a).r.w=0 then C.r+1 else groupAt C a C.r,task a⟩

variable {C : Cuts b.problem J} {task : Nat → Fin 7} {ids : List Nat}

theorem tagLabel65 (best : Best b.problem J) (perm : ids.Perm (others65 b)) :
    label (grading C best) (C.r+1) (ids.map (tag65 C task)) := by
  intro z m lt
  obtain ⟨a,ma,rfl⟩ := List.mem_map.mp m
  obtain ⟨v,x,y⟩ := (otherMem65 b a).mp (perm.mem_iff.mp ma)
  simp only [tag65] at lt
  split at lt
  · omega
  next nz =>
    exact ⟨a,⟨v,ordinary b x y,by omega⟩,by simp only [tag65,ite_eq_right nz,grading],rfl⟩

def which65 (z : Ticket) (j t : Nat) := decide (z.group=j ∧ z.task.val=t)

theorem subSteps65 (e j t x y : Nat) (s : Nat → Seg) (z : Nat → Ticket)
    (asc : (ids.map z).Pairwise (fun a b => a.length≤b.length)) (le : x≤y)
    (cover : ∀ v, x≤v → v<y → ∃ a∈ids, (z a).group=j ∧ (z a).task.val=t ∧
      v∈block (s a) ∧ (s a).x+2*(s a).w-1+e≤(z a).length) :
    Steps e x (select (ids.map z) j t) y := by
  let f := fun a => which65 (z a) j t
  have ex (v : Nat) (lo : x≤v) (hi : v<y) := cover v lo hi
  obtain ⟨l,perm,step⟩ := coverSteps65 e s (Ticket.length ∘ z) (ids.filter f) x y le (by
    intro v lo hi
    obtain ⟨a,m,g,r,u,w⟩ := ex v lo hi
    exact ⟨a,List.mem_filter.mpr ⟨m,decide_eq_true ⟨g,r⟩⟩,u,w⟩)
  have ord : (select (ids.map z) j t).Pairwise (· ≤ ·) :=
    List.pairwise_map.mpr (asc.filter _)
  have p : l.Perm (select (ids.map z) j t) := by
    rw [select,List.filter_map,List.map_map]
    exact perm
  rw [←sortedEq65 p ord]
  exact sortGap e x y l step

#print axioms tagLabel65
#print axioms subSteps65
end Cooling65.Packing
