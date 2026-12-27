import R009Strata9
namespace Hex.Bands
open Tree

theorem childCells (t : Tree) : t.cells = t.kids.flatMap cells ++ [t.root] := by
  induction t with
  | seed => rfl
  | merge a b h _ =>
    simp only [cells,kids,root,List.flatMap_cons,List.append_assoc]
    rw [← h]

theorem short {t : Tree} (g : t.legal) (r : t.root.2 = 3)
    {b : Tree} (e : b ∈ t.kids) (m : b.mass ≤ 4) :
    b.cells.countP low = 0 ∧ b.cells.countP high < b.mass := by
  obtain ⟨u,v⟩ := child g e
  have k := beside v (show near b.root b.root 0 by simp [near])
  have row := k.2.1
  constructor
  · apply List.countP_eq_zero.mpr
    intro x hx
    have := (bounded u (d:=2) (by omega) _ hx).2.1
    simp [low];omega
  · have le := List.countP_le_length (l:=b.cells) (p:=high)
    have ne : b.cells.countP high ≠ b.cells.length := by
      intro eq
      have := List.countP_eq_length.mp eq _ (root_mem b)
      simp [high,onRow] at this
      omega
    unfold mass
    omega

theorem pulled {t : Tree} (g : t.legal) (r : t.root.2 = 3)
    {a : Tree} (e : a ∈ t.kids) (m : a.mass ≤ 8) (hit : 0 < a.cells.countP low) :
    a.cells.countP high = 0 := by
  obtain ⟨u,v⟩ := child g e
  have k := (beside v (show near a.root a.root 0 by simp [near])).2.1
  obtain ⟨x,hx,l⟩ := List.countP_pos_iff.mp hit
  simp [low] at l
  have dist := (bounded u (d:=3) (by omega) x hx).2.1
  obtain ⟨z,_,hz⟩ := one_tip u (d:=2) m
  have eq : x=z := by
    by_cases e : x=z
    · exact e
    have := (hz x hx e).2.1
    omega
  subst z
  apply List.countP_eq_zero.mpr
  intro y hy h
  simp [high,onRow] at h
  have ne : y ≠ x := by intro w; subst y;omega
  have := (hz _ hy ne).2.1
  omega

theorem halfC {t : Tree} (g : t.Built) (m : 15 ≤ t.mass)
    (d : t.degree=4) (r : t.root.2=3) (hit : 0 < t.cells.countP low) :
    t.cells.countP high ≤ 4 := by
  obtain ⟨a,b,c,f,e,ma,mb,mc,mf⟩ := halfChildren g m d
  obtain ⟨bl,bh⟩ := short g.1 r (b:=b) (by simp [e]) (by omega)
  obtain ⟨cl,ch⟩ := short g.1 r (b:=c) (by simp [e]) (by omega)
  obtain ⟨fl,fh⟩ := short g.1 r (b:=f) (by simp [e]) (by omega)
  have rl : low t.root = false := by simp [low,r]
  have rh : high t.root = false := by simp [high,onRow,r]
  rw [childCells t] at hit ⊢
  simp [e,bl,cl,fl,rl,rh] at hit ⊢
  have h : 0 < a.cells.countP low := by simpa using hit
  have ah := pulled g.1 r (a:=a) (by simp [e]) (by omega) h
  omega

theorem lossC {a b : Tree} (g : (merge a b).Built) (m : 31 ≤ (merge a b).mass)
    (r : a.root.2=3) (s : b.root.2=3) (hit : 2 ≤ (merge a b).cells.countP low) :
    (merge a b).cells.countP high ≤ 8 := by
  obtain ⟨i,j,e,p,q,_,ma,mb,n,da,db⟩ := splitLarge g m
  cases e
  have u := (lowerRow p.2 (reaches p.1 (by omega)) (by omega)).2
  have v := (lowerRow q.2 (reaches q.1 n) (by omega)).2
  simp only [cells,List.countP_append] at hit ⊢
  simp [r,s] at u v
  have aa := halfC p (by omega) da r (by omega)
  have bb := halfC q mb db s (by omega)
  omega
#print axioms lossC
end Hex.Bands
