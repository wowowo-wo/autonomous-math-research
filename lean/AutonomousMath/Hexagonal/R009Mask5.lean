import R009Normalize5
namespace Hex.Five
open Tree

def idx (p : V) : Nat := p.1.toNat * 5 + p.2.toNat
def bit (p : V) : Nat := 2 ^ idx p
def mask : List V → Nat
| [] => 0
| p::ps => bit p ||| mask ps
def hit (m : Nat) (p : V) : Bool := m.testBit (idx p)
def InBox (l : List V) := ∀ x ∈ l, Fits 12 5 x

theorem mask_add (l r : List V) : mask (l++r) = mask l ||| mask r := by
  induction l with
  | nil => simp [mask]
  | cons a l ih => simp only [List.cons_append,mask,ih,Nat.or_assoc]

theorem has (l : List V) (i : Nat) :
    (mask l).testBit i = true ↔ ∃ p ∈ l, idx p = i := by
  induction l with
  | nil => simp [mask]
  | cons a l ih =>
    rw [mask,Nat.testBit_or,Bool.or_eq_true_iff,ih,bit,Nat.testBit_two_pow,decide_eq_true_eq]
    constructor
    · rintro (e|⟨p,h,g⟩)
      · exact ⟨a,by simp,e⟩
      exact ⟨_,List.mem_cons_of_mem _ h,g⟩
    rintro ⟨p,h,f⟩
    rcases List.mem_cons.mp h with rfl|e
    · exact .inl f
    exact .inr ⟨p,e,f⟩

theorem injectIdx {x y : V} (u : Fits 12 5 x) (v : Fits 12 5 y) (h : idx x=idx y) :
    x=y := by
  unfold Fits at u v
  unfold idx at h
  apply Prod.ext <;> omega

theorem hit_iff {l : List V} {p : V} (h : InBox l) (f : Fits 12 5 p) :
    hit (mask l) p ↔ p ∈ l := by
  rw [hit,has]
  constructor
  · rintro ⟨x,e,g⟩
    exact injectIdx (h x e) f g ▸ e
  exact fun e => ⟨p,e,rfl⟩

theorem cleanAnd {l r : List V} (n : (l++r).Nodup) (h : InBox (l++r)) :
    mask l &&& mask r = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases a : (mask l).testBit i <;> cases b : (mask r).testBit i <;> simp
  obtain ⟨x,e,f⟩ := (has l i).mp a
  obtain ⟨y,g,k⟩ := (has r i).mp b
  exact (List.nodup_append.mp n).2.2 x e y g (injectIdx
    (h _ (List.mem_append_left _ e)) (h _ (List.mem_append_right _ g)) (f.trans k.symm))

def dedup (l : List Nat) := (Std.HashSet.ofList l).toList
theorem keep {l : List Nat} {a : Nat} (h : a ∈ l) : a ∈ dedup l := by
  simpa [dedup,Std.HashSet.mem_toList,Std.HashSet.mem_ofList] using h

def join (l r : List Nat) := l.flatMap fun x =>
  r.filterMap (fun y => if x &&& y = 0 then some (x ||| y) else none)

theorem combineMasks {u v : List Nat} {l r : List V}
    (nd : (l++r).Nodup) (f : InBox (l++r)) (a : mask l ∈ u) (b : mask r ∈ v) :
    mask (l++r) ∈ join u v := by
  apply List.mem_flatMap.mpr
  refine ⟨_,a,List.mem_filterMap.mpr ⟨_,b,?_⟩⟩
  simp [cleanAnd nd f,mask_add]

def fitB (x : V) : Bool := decide (0 ≤ x.1 ∧ x.1 < 12 ∧ 0 ≤ x.2 ∧ x.2 < 5)
theorem fitB_iff (x : V) : fitB x ↔ Fits 12 5 x := by simp [fitB,Fits]
def nbr (x : V) : List V := (dirs.map (add x)).filter fitB
theorem neighbor {x y : V} (a : Adj x y) (f : Fits 12 5 y) : y ∈ nbr x :=
  List.mem_filter.mpr ⟨List.mem_map.mpr ⟨sub y x,a,by apply Prod.ext <;>
    simp [add,sub] <;> omega⟩,(fitB_iff y).mpr f⟩

def forbidden := nbr (5,2) ++ nbr (6,2)
def branches : Nat → V → Nat → List Nat
| 0,_,_ => []
| fuel+1,x,n =>
  if n=1 then [bit x] else
  dedup ((List.range (n/2)).flatMap fun b =>
    join (branches fuel x (n-(b+1)))
      ((nbr x).flatMap fun y =>
        if y ∈ forbidden then [] else branches fuel y (b+1)))

def Avoid (t : Tree) := ∀ x ∈ t.cells, x ∈ forbidden → x=t.root

theorem branch {t : Tree} (g : t.Built) (f : InBox t.cells) (ok : Avoid t)
    (fuel : Nat) (k : t.mass ≤ fuel) : mask t.cells ∈ branches fuel t.root t.mass := by
  induction t generalizing fuel with
  | seed x =>
    cases fuel with
    | zero => have := mass_pos (seed x);omega
    | succ fuel => simp [branches,mass,cells,mask,root]
  | merge a b ia ib =>
    obtain ⟨pa,pb⟩ := merge_built g
    have h := g.1.2.2.2
    have u := mass_pos a
    have v := mass_pos b
    have m := merge_mass a b
    cases fuel with
    | zero => omega
    | succ fuel =>
      have fa : InBox a.cells := fun x e => f x (List.mem_append_right _ e)
      have fb : InBox b.cells := fun x e => f x (List.mem_append_left _ e)
      have forbid (x : V) (hx : x ∈ b.cells) : x ∉ forbidden := fun y =>
        (List.nodup_append.mp g.2).2.2 _ hx _ a.root_mem (ok x (List.mem_append_left _ hx) y)
      have ha := ia pa fa (fun x e => ok _ (List.mem_append_right _ e)) fuel (by omega)
      have hb := ib pb fb (fun x e n => False.elim (forbid _ e n)) fuel (by omega)
      rw [branches,ite_eq_right (by omega)]
      apply keep
      apply List.mem_flatMap.mpr
      refine ⟨b.mass-1,List.mem_range.mpr (by omega),?_⟩
      rw [show b.mass-1+1=b.mass by omega,show (merge a b).mass-b.mass=a.mass by omega]
      have na := neighbor g.1.2.2.1 (fb _ b.root_mem)
      rw [cells,mask_add,Nat.or_comm,← mask_add]
      have perm : (a.cells++b.cells).Perm (merge a b).cells := List.perm_append_comm
      apply combineMasks (perm.nodup_iff.mpr g.2) (fun x e => f x (perm.subset e)) ha
      exact List.mem_flatMap.mpr ⟨b.root,na,by simpa [forbid _ b.root_mem] using hb⟩
#print axioms branch
end Hex.Five
