import Std
namespace Hex
abbrev V := Int × Int
abbrev D := Fin 6

def dirs : List V := [(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def off (i : D) : V := dirs[i]
def add (x y : V) : V := (x.1+y.1,x.2+y.2)
def sub (x y : V) : V := (x.1-y.1,x.2-y.2)
def Adj (p q : V) : Prop := sub q p ∈ dirs

def cross (x : V) := x :: dirs.map (add x)
def stencil (l : List V) := (cross (0,0) ++ l.flatMap cross).eraseDups
theorem single : ∀ i : D, (stencil [off i]).length ≤ 10 := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem four : ∀ i j k l : D, (stencil [off i,off j,off k,off l]).length ≤ 17 := by
  decide +kernel

theorem direction {p q} (a : Adj p q) : ∃ i, sub q p = off i := by
  obtain ⟨i,hi,w⟩ := List.mem_iff_getElem.mp a
  exact ⟨⟨i,hi⟩,w.symm⟩
theorem center {l} (p : V) : sub p p ∈ stencil l := by simp [stencil,cross,sub]
theorem next {p q} {l} (a : Adj p q) : sub q p ∈ stencil l := by
  apply List.mem_eraseDups.mpr
  apply List.mem_append_left
  apply List.mem_cons.mpr
  exact Or.inr (List.mem_map.mpr ⟨_,a,by simp [add]⟩)

theorem beyond {p q u} {l} (a : sub q p ∈ l) (b : Adj q u) :
    sub u p ∈ stencil l := by
  apply List.mem_eraseDups.mpr
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨_,a,List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨_,b,?_⟩))⟩
  apply Prod.ext <;> simp [add,sub] <;> omega

theorem inject (p : V) {l : List V} (h : l.Nodup) : (l.map (fun z => sub z p)).Nodup := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨d,r⟩ := List.nodup_cons.mp h
    rw [List.map_cons]
    refine List.nodup_cons.mpr ⟨?_,ih r⟩
    intro bad
    obtain ⟨w,hw,e⟩ := List.mem_map.mp bad
    simp only [sub,Prod.mk.injEq] at e
    have : w = x := Prod.ext (by omega) (by omega)
    exact d (this ▸ hw)

theorem count {p : V} {l m : List V} (nd : l.Nodup) (w : ∀ z ∈ l, sub z p ∈ m) :
    l.length ≤ m.length := by
  rw [← List.length_map (fun z => sub z p) (as:=l)]
  apply (inject p nd).length_le_of_subset
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  exact w x hx

/-- 'merge a b' sends b to a, so the resulting root is the old root of a. -/
inductive Tree where
  | seed (p : V)
  | merge (a b : Tree)
  deriving Inhabited

def Tree.root : Tree → V
  | .seed p => p
  | .merge a _ => a.root
def Tree.cells : Tree → List V
  | .seed p => [p]
  | .merge a b => b.cells ++ a.cells
def Tree.kids : Tree → List Tree
  | .seed _ => []
  | .merge a b => b :: a.kids
def Tree.mass (t : Tree) := t.cells.length
def Tree.degree (t : Tree) := t.kids.length
def Tree.legal : Tree → Prop
  | .seed _ => True
  | .merge a b => a.legal ∧ b.legal ∧ Adj a.root b.root ∧ b.mass ≤ a.mass
def Tree.Built (t : Tree) := t.legal ∧ t.cells.Nodup
def Tree.star (t : Tree) := t.kids.map Tree.root ++ [t.root]
def Tree.pick (l : List V) (p : V) (c : Tree) :=
  if sub c.root p ∈ l then c.star else [c.root]
def Tree.chosen (l : List V) (t : Tree) :=
  t.kids.flatMap (Tree.pick l t.root) ++ [t.root]

namespace Tree
theorem root_mem (t : Tree) : t.root ∈ t.cells := by
  induction t with
  | seed => simp [root,cells]
  | merge a b ia _ => exact List.mem_append_right _ ia

theorem star_sub (t : Tree) : t.star.Sublist t.cells := by
  induction t with
  | seed => simp [star,cells,root,kids]
  | merge a b ia _ => exact (List.singleton_sublist.mpr b.root_mem).append ia
theorem pick_sub (l p c) : (pick l p c).Sublist c.cells := by
  unfold pick
  split
  · exact c.star_sub
  · exact List.singleton_sublist.mpr c.root_mem
theorem chosen_sub (t : Tree) (l) : (chosen l t).Sublist t.cells := by
  induction t with
  | seed => simp [chosen,cells,root,kids]
  | merge a b ia _ =>
    simp only [chosen,kids,List.flatMap_cons,List.append_assoc,root,cells]
    exact (pick_sub _ _ _).append ia

theorem child {t c : Tree} (h : t.legal) (hc : c ∈ t.kids) : c.legal ∧ Adj t.root c.root := by
  induction t with
  | seed => simp [kids] at hc
  | merge a b ia _ =>
    rcases List.mem_cons.mp hc with rfl|e
    · exact ⟨h.2.1,h.2.2.1⟩
    · exact ia h.1 e

theorem size_bound {t : Tree} (h : t.legal) : t.mass ≤ 2^t.degree := by
  induction t with
  | seed => simp [mass,cells,degree,kids]
  | merge a b ia _ =>
    have u := ia h.1
    have w := h.2.2.2
    simp only [mass,cells,List.length_append]
    change b.mass + a.mass ≤ 2^(a.degree+1)
    rw [Nat.pow_succ];omega

theorem low_degree {t : Tree} (h : t.legal) {n : Nat} (d : t.degree ≤ n) :
    t.mass ≤ 2^n := Nat.le_trans (size_bound h) (Nat.pow_le_pow_right (by decide) d)

theorem degree_six {t : Tree} (h : t.Built) : t.degree ≤ 6 := by
  have a := ((List.nodup_append.mp (List.Nodup.sublist t.star_sub h.2))).1
  have b : (t.kids.map root).length ≤ dirs.length := by
    apply count (p:=t.root) a
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact (child h.1 hy).2
  simpa [degree,dirs] using b

theorem chosen_count {t : Tree} (h : t.Built) (l : List V) :
    (t.chosen l).length ≤ (stencil l).length := by
  apply count (p:=t.root) (List.Nodup.sublist (t.chosen_sub l) h.2)
  intro u hu
  rcases List.mem_append.mp hu with m|m
  · obtain ⟨v,hv,j⟩ := List.mem_flatMap.mp m
    obtain ⟨valid,adj⟩ := child h.1 hv
    unfold pick at j
    split at j
    next a =>
      rcases List.mem_append.mp j with w|w
      · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp w
        exact beyond a (child valid hz).2
      · simp only [List.mem_singleton] at w;subst u;exact next adj
    next =>
      simp only [List.mem_singleton] at j;subst u;exact next adj
  · simp only [List.mem_singleton] at m;subst u;exact center _

end Tree
end Hex
