import R009Mask5
namespace Hex.Five
open Tree
theorem starCover {a b : Tree} (g : (merge a b).Built) (m : 31 ≤ (merge a b).mass)
    {p : V} (h : Adj a.root p ∨ Adj b.root p) :
    p ∈ b.star ++ a.star := by
  obtain ⟨i,j,eq,pa,pb,ad,ma,_,mb,da,db⟩ := splitLarge g (by omega)
  cases eq
  obtain ⟨i,di⟩ := direction ad
  have sub : (b.star ++ a.star).Sublist (merge a b).cells := b.star_sub.append a.star_sub
  have bound (x : V) (hx : x ∈ b.star ++ a.star) :
      Hex.sub x a.root ∈ stencil [off i] := by
    rcases List.mem_append.mp hx with u|u
    · rcases List.mem_append.mp u with e|e
      · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp e
        exact beyond (List.mem_singleton.mpr di) (child pb.1 hc).2
      rw [List.mem_singleton.mp e]
      exact next ad
    rcases List.mem_append.mp u with e|e
    · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp e
      exact next (child pa.1 hc).2
    rw [List.mem_singleton.mp e]
    exact center _
  apply Classical.byContradiction
  intro no
  have nd := List.nodup_cons.mpr ⟨no,List.Nodup.sublist sub g.2⟩
  have v := count (p:=a.root) (m:=stencil [off i]) nd (by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact h.elim (fun e => next e) (fun e => beyond (List.mem_singleton.mpr di) e)
    exact bound _ hx)
  simp only [List.length_cons,List.length_append,star_len,da,db] at v
  have := single i
  omega

theorem childCells (t : Tree) : t.cells = t.kids.flatMap cells ++ [t.root] := by
  induction t with
  | seed => rfl
  | merge a b h _ =>
    simp only [cells,kids,root,List.flatMap_cons,List.append_assoc]
    rw [← h]


def twigs (t : Tree) := t.kids.flatMap cells

theorem unpack (t : Tree) : (t.kids.flatMap twigs ++ t.star).Perm t.cells := by
  rw [childCells t]
  unfold star
  rw [← List.append_assoc]
  apply List.Perm.append_right
  induction t.kids with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons,List.map_cons,List.append_assoc]
    rw [childCells a, List.append_assoc]
    apply List.Perm.append_left
    apply List.Perm.trans _ (ih.cons a.root)
    exact List.perm_middle

theorem avoidAll {t : Tree} (g : t.Built) (sat : ∀ x ∈ t.cells, x ∈ forbidden → x ∈ t.star)
    (a : Tree) (e : a ∈ t.kids) : Avoid a := by
  intro x hx h
  rw [childCells a] at hx
  rcases List.mem_append.mp hx with f|f
  · have z : x ∈ t.kids.flatMap twigs := List.mem_flatMap.mpr ⟨a,e,f⟩
    have perm := unpack t
    have n := (List.nodup_append.mp (perm.nodup_iff.mpr g.2)).2.2
    have k := sat x (perm.subset (List.mem_append_left _ z)) h
    exact False.elim (n _ z _ k rfl)
  exact List.mem_singleton.mp f

def choices (r : V) (n : Nat) : List Nat :=
  dedup ((nbr r).flatMap fun x =>
    if x=(5,2) ∨ x=(6,2) then [] else branches 8 x n)

def halves (r : V) (m : Nat) : List Nat :=
  dedup (join (choices r (m-8)) (dedup (join (choices r 4)
    (dedup (join (choices r 2) (dedup (join (choices r 1) [bit r])))))))

def Ready (l : List V) := l.Nodup ∧ InBox l

theorem glue {l r : List V} {u v : List Nat} (g : Ready (l++r))
    (p : mask l ∈ u) (q : Ready r → mask r ∈ v) : mask (l++r) ∈ dedup (join u v) :=
  keep (combineMasks g.1 g.2 p (q ⟨(List.nodup_append.mp g.1).2.1,
    fun x e => g.2 x (List.mem_append_right _ e)⟩))

theorem half {t : Tree} (g : t.Built) (f : InBox t.cells)
    (d : t.degree=4) (m : 15 ≤ t.mass)
    (sat : ∀ x ∈ t.cells, x ∈ forbidden → x ∈ t.star)
    (no : ∀ u ∈ t.kids, ¬(u.root=(5,2) ∨ u.root=(6,2))) :
    mask t.cells ∈ halves t.root t.mass := by
  obtain ⟨a,b,c,k,e,ma,mb,mc,mk⟩ := halfChildren g m d
  have step (u : Tree) (hu : u ∈ t.kids) (n : Nat) (eq : u.mass=n) (le : n ≤ 8) :
      mask u.cells ∈ choices t.root n := by
    obtain ⟨gu,ad⟩ := child g.1 hu
    have sub : u.cells.Sublist t.cells := by
      rw [childCells t]
      apply List.Sublist.trans _ (List.sublist_append_left _ _)
      have aux (l : List Tree) (h : u ∈ l) : u.cells.Sublist (l.flatMap cells) := by
        induction l with
        | nil => simp at h
        | cons v l ih =>
          rcases List.mem_cons.mp h with rfl|z
          · exact List.sublist_append_left _ _
          exact (ih z).trans (List.sublist_append_right _ _)
      exact aux _ hu
    have fit : InBox u.cells := fun x hx => f x (sub.subset hx)
    apply keep
    apply List.mem_flatMap.mpr
    refine ⟨u.root,neighbor ad (fit _ u.root_mem),?_⟩
    rw [ite_eq_right (no u hu),← eq]
    exact branch ⟨gu,List.Nodup.sublist sub g.2⟩ fit (avoidAll g sat u hu) 8 (by omega)
  have s := total t
  simp only [e,wt,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil] at s
  have ready : Ready t.cells := ⟨g.2,f⟩
  rw [childCells t] at ready ⊢
  simp only [e,List.flatMap_cons,List.flatMap_nil,List.nil_append,List.append_assoc] at ready ⊢
  refine glue ready (step a (by simp [e]) _ (by omega) (by omega)) (fun g1 =>
    glue g1 (step b (by simp [e]) _ mb (by decide)) (fun g2 =>
      glue g2 (step c (by simp [e]) _ mc (by decide)) (fun g3 =>
        glue g3 (step k (by simp [e]) _ mk (by decide)) (fun _ => ?_))))
  simp [mask]
#print axioms half
end Hex.Five
