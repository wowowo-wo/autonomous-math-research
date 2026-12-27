import R009Reach9
import R009Slots9
namespace Hex.Bands
open Tree

theorem exactHalo {a : Tree} (pa : a.Built) (ma : a.mass = 16) (da : a.degree=4)
    (ra : a.root.2=3) (full : 8 ≤ a.cells.countP high) :
    a.halo.length=11 ∧ a.halo.countP mid = a.cells.countP mid := by
  obtain ⟨_,_,size,sub,dist⟩ := half_limits pa (by omega) (by omega) da
  have lower := List.Sublist.countP_le (p:=mid) sub
  have h := (parts a.halo).1
  have k := (parts a.cells).1
  have l : a.halo.countP low = 0 := by
    apply List.countP_eq_zero.mpr
    intro x hx
    have := (dist x hx).2.1
    simp [low];omega
  have small : a.halo.countP high ≤ 3 := by
    rw [List.countP_eq_length_filter]
    have eq : (line a.root.1 1 3).length = 3 := by simp [line]
    rw [← eq]
    apply List.Nodup.length_le_of_subset ((List.Nodup.sublist sub pa.2).filter _)
    intro x hx
    obtain ⟨hx,w⟩ := List.mem_filter.mp hx
    simp [high,onRow] at w
    have f := dist _ hx
    unfold near at f
    apply inside <;> omega
  unfold mass at ma
  omega

theorem splitCount {L : List Tree} {F G : Tree → List V}
    (le : ∀ t, (F t).countP mid ≤ (G t).countP mid)
    (eq : (L.flatMap F).countP mid = (L.flatMap G).countP mid) :
    ∀ t ∈ L, (F t).countP mid = (G t).countP mid := by
  have mono (l : List Tree) : (l.flatMap F).countP mid ≤ (l.flatMap G).countP mid := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.flatMap_cons,List.countP_append]
      exact Nat.add_le_add (le a) ih
  induction L with
  | nil => simp
  | cons a l ih =>
    have h := mono l
    have w := le a
    simp only [List.flatMap_cons,List.countP_append] at eq
    intro t ht
    rcases List.mem_cons.mp ht with rfl|e
    · omega
    exact ih (by omega) t e

theorem clean {a c v : Tree} (eq : a.halo.countP mid = a.cells.countP mid)
    (e : c ∈ a.kids) (f : v ∈ c.kids) :
    [v.root].countP mid = v.cells.countP mid := by
  rw [childCells a] at eq
  simp only [halo,List.countP_append,Nat.add_right_cancel_iff] at eq
  have cw := splitCount (F:=star) (G:=cells) (fun t => t.star_sub.countP_le) eq c e
  rw [childCells c] at cw
  simp only [star,List.countP_append,Nat.add_right_cancel_iff] at cw
  have h : (c.kids.flatMap (fun t => [t.root])).countP mid =
      (c.kids.flatMap cells).countP mid := by
    have aux (l : List Tree) : l.flatMap (fun t => [t.root]) = l.map root := by
      induction l with
      | nil => rfl
      | cons a l ih => simp [ih]
    rw [aux]
    exact cw
  exact splitCount (F:=fun t => [t.root]) (G:=cells)
    (fun t => (List.singleton_sublist.mpr t.root_mem).countP_le) h v f

def eligible (p : V) := decide (p.2 < 3)
theorem required {a c v : Tree} (g : a.legal) (ra : a.root.2=3)
    (eq : a.halo.countP mid = a.cells.countP mid)
    (e : c ∈ a.kids) (f : v ∈ c.kids) (m : 1 < v.mass) : eligible v.root := by
  have k := clean eq e f
  obtain ⟨gc,ac⟩ := child g e
  obtain ⟨gv,cv⟩ := child gc f
  have d := (beside ac (beside cv (show near v.root v.root 0 by simp [near]))).2.1
  have pos : 0 < v.degree := by
    by_cases q : v.degree ≤ 0
    · have := low_degree gv q;omega
    omega
  have l := List.Sublist.countP_le (p:=mid) v.star_sub
  simp only [star,List.countP_append] at l
  have no : (v.kids.map root).countP mid = 0 := by omega
  obtain ⟨u,hu⟩ := List.length_pos_iff_exists_mem.mp (show 0 < v.kids.length from pos)
  have ne := List.countP_eq_zero.mp no _ (List.mem_map.mpr ⟨u,hu,rfl⟩)
  have z := (beside (child gv hu).2 (show near u.root u.root 0 by simp [near])).2.1
  simp [mid,low,high,onRow] at ne
  simp [eligible];omega
#print axioms required

theorem need8 {a u : Tree} (g : a.legal) (ra : a.root.2=3)
    (eq : a.halo.countP mid = a.cells.countP mid)
    (e : u ∈ a.kids) (m : u.mass=8) (d : u.degree=3) :
    2 ≤ ((layer u).filter eligible).length := by
  have aux (l : List Tree) (h : l.length=3) : ∃ i j k, l=[i,j,k] := by
    obtain ⟨_,_,_,i,j,k,t⟩ := sixList (l:=u::u::u::l) (by simp [h])
    simp only [List.cons.injEq] at t
    exact ⟨_,_,_,t.2.2.2⟩
  obtain ⟨i,j,k,h⟩ := aux _ d
  have t := total u
  have v := serial (child g e).1
  simp only [h,Ordered,wt,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil] at t v
  have x := required g ra eq e (v:=i) (by simp [h]) (by omega)
  have y := required g ra eq e (v:=j) (by simp [h]) (by omega)
  simp [layer,h,x,y]

theorem need4 {a u : Tree} (g : a.legal) (ra : a.root.2=3)
    (eq : a.halo.countP mid = a.cells.countP mid)
    (e : u ∈ a.kids) (m : u.mass=4) (d : u.degree=2) :
    1 ≤ ((layer u).filter eligible).length := by
  have aux (l : List Tree) (h : l.length=2) : ∃ i j, l=[i,j] := by
    obtain ⟨_,_,_,_,i,j,t⟩ := sixList (l:=u::u::u::u::l) (by simp [h])
    simp only [List.cons.injEq] at t
    exact ⟨_,_,t.2.2.2.2⟩
  obtain ⟨i,j,h⟩ := aux _ d
  have t := total u
  have v := serial (child g e).1
  simp only [h,Ordered,wt,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil] at t v
  have x := required g ra eq e (v:=i) (by simp [h]) (by omega)
  simp [layer,h,x]
end Hex.Bands
