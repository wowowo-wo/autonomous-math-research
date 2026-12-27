import R009Saturate9
namespace Hex.Bands
open Tree

theorem kid_mass {t c : Tree} (g : t.legal) (h : c ∈ t.kids) :
    2*c.mass ≤ t.mass := by
  induction t with
  | seed => simp [kids] at h
  | merge a b ih _ =>
    rw [merge_mass]
    rcases List.mem_cons.mp h with e|e
    · subst c;have := g.2.2.2;omega
    have := ih g.1 e
    omega

theorem kidSub {t c : Tree} (h : c ∈ t.kids) : c.cells.Sublist t.cells := by
  induction t with
  | seed => simp [kids] at h
  | merge a b ih _ =>
    rcases List.mem_cons.mp h with e|e
    · subst c;exact List.sublist_append_left _ _
    exact (ih e).trans (List.sublist_append_right _ _)

def bonusRow (x : V) := high x || onRow 8 x
def block (p q z : V) :=
  (q.1=p.1 ∧ z.1=p.1+2 ∧ z.2=2) ∨ (q.1=p.1-1 ∧ z.1=p.1-1 ∧ z.2=2)

theorem bonusSplit (L : List V) :
    L.countP bonusRow = L.countP high + L.countP (onRow 8) := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have excl : high x → onRow 8 x → False := by simp [high,onRow];intros;omega
    cases u : high x <;> cases v : onRow 8 x <;>
      simp only [List.countP_cons,bonusRow,u,v] at excl ⊢ <;> simp at excl ⊢ <;> omega

theorem bonus_one {t : Tree} {d : Nat} (g : t.Built) (n : t.mass ≤ 2^(d+1))
    (f : ∀ x, near t.root x d → ¬bonusRow x) : t.cells.countP bonusRow ≤ 1 := by
  obtain ⟨z,_,hz⟩ := one_tip g.1 n
  rw [List.countP_eq_length_filter]
  change _ ≤ [z].length
  apply List.Nodup.length_le_of_subset (g.2.filter _)
  intro x e
  obtain ⟨hx,w⟩ := List.mem_filter.mp e
  apply List.mem_singleton.mpr
  by_cases h : x=z
  · exact h
  exact False.elim (f x (hz x hx h) w)

variable {a b : Tree}
theorem moveUp {p q : V} (e : Adj p q) (h : q.2 < p.2) :
    q.2 = p.2-1 ∧ (q.1=p.1 ∨ q.1=p.1+1) := by
  simp [Adj,dirs,sub] at e
  omega

theorem towards {c : Tree} (g : (merge b a).Built) (m : (merge b a).mass=32)
    (p : a.root.2=3) (q : b.root.2=4) (e : c ∈ b.kids)
    (r : c.root.2=3) (n : c.mass ≤ 4) (t : 0 < c.cells.countP bonusRow) :
    ∃ z ∈ b.cells, block a.root b.root z := by
  obtain ⟨gc,ac⟩ := child g.1.1 e
  obtain ⟨x,hx,h⟩ := List.countP_pos_iff.mp t
  simp [bonusRow,high,onRow] at h
  rw [childCells] at hx
  rcases List.mem_append.mp hx with f|f
  · obtain ⟨v,hv,hx⟩ := List.mem_flatMap.mp f
    obtain ⟨gv,cv⟩ := child gc hv
    have sz := kid_mass gc hv
    have z := (bounded gv (d:=1) (by omega) _ hx).2.1
    have u : v.root ∈ layer c := List.mem_map.mpr ⟨v,hv,rfl⟩
    have k := (escape g m e u).2
    have j := g.1.2.2.1
    refine ⟨v.root,(kidSub e).subset (layerSub c |>.subset u),?_⟩
    have ne : c.root ≠ a.root := fun eq =>
      (List.nodup_append.mp g.2).2.2 _ a.root_mem _ ((kidSub e).subset c.root_mem) eq.symm
    have nx : c.root.1 ≠ a.root.1 := fun eq => ne (Prod.ext eq (by omega))
    have ly := (beside cv (show near v.root v.root 0 by simp [near])).2.1
    have va := moveUp cv (by omega)
    have ba := moveUp j (by omega)
    have bc := moveUp ac (by omega)
    have kn : v.root.1 ≠ a.root.1 ∧ v.root.1 ≠ a.root.1+1 := by
      constructor <;> intro e1 <;> apply k <;> simp [Adj,dirs,sub] <;> omega
    unfold block
    omega
  · rw [List.mem_singleton.mp f] at h;omega

theorem yBound (g : (merge b a).Built) (m : (merge b a).mass=32)
    (p : a.root.2=3) (q : b.root.2=4) :
    b.cells.countP high + b.cells.countP (onRow 8) ≤ 2 ∧
    (2 ≤ b.cells.countP high + b.cells.countP (onRow 8) →
       ∃ z ∈ b.cells, block a.root b.root z) := by
  obtain ⟨i,j,eq,pb,pa,ad,mb,_,_,db,da⟩ := splitLarge g (by omega)
  cases eq
  obtain ⟨u,v,w,f,e,hu,hv,hw,hf⟩ := halfChildren pb (by omega) db
  have rows (c : Tree) (s : c ∈ b.kids) :
      3 ≤ c.root.2 ∧ c.root.2 ≤ 5 ∧ (c.root.2=3 → c.mass ≤ 4) := by
    have h := (child pb.1 s).2
    have l := (beside h (show near c.root c.root 0 by simp [near])).2.1
    refine ⟨by omega,by omega,?_⟩
    intro y
    apply limit g db da s shortStencil.2
    · simp [Adj,dirs,sub,up] at ad ⊢;omega
    · simp [Adj,dirs,sub,up] at h ⊢;omega
  have built (c : Tree) (s : c ∈ b.kids) : c.Built :=
    ⟨(child pb.1 s).1,List.Nodup.sublist (kidSub s) pb.2⟩
  have zero (c : Tree) (s : c ∈ b.kids) (n : c.mass ≤ 2) :
      c.cells.countP bonusRow = 0 := by
    have rr := rows c s
    apply List.countP_eq_zero.mpr
    intro x hx
    have := (bounded (built c s).1 (d:=1) (by omega) _ hx).2.1
    simp [bonusRow,high,onRow];omega
  have eu : u ∈ b.kids := by simp [e]
  have ev : v ∈ b.kids := by simp [e]
  have ru := rows u eu
  have rv := rows v ev
  have su := bonus_one (built u eu) (d:=2) (by omega) (by
    intro x hx;have := hx.2.1;simp [bonusRow,high,onRow];omega)
  have sv := bonus_one (built v ev) (d:=1) (by omega) (by
    intro x hx;have := hx.2.1;simp [bonusRow,high,onRow];omega)
  have root0 : bonusRow b.root = false := by simp [bonusRow,high,onRow,q]
  have eq : b.cells.countP high + b.cells.countP (onRow 8) =
      u.cells.countP bonusRow + v.cells.countP bonusRow := by
    rw [← bonusSplit,childCells b]
    simp [e,root0,zero w (by simp [e]) (by omega),zero f (by simp [e]) (by omega)]
  rw [eq]
  refine ⟨by omega,?_⟩
  intro full
  have hit : 0 < v.cells.countP bonusRow := by omega
  apply towards g m p q ev _ (by omega) hit
  obtain ⟨x,hx,h⟩ := List.countP_pos_iff.mp hit
  have := (bounded (built v ev).1 (d:=2) (by omega) _ hx).2.1
  simp [bonusRow,high,onRow] at h
  omega
#print axioms yBound
end Hex.Bands
