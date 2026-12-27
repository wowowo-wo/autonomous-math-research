import R009Rows9
namespace Hex.Bands
open Tree
def earlier (a b : Pair9) := decide (a.1 ≤ b.1)

theorem fourGroups {L : List V} (plain : Plain L 4) :
    ∃ a b c d : Pair9, Top a.2 a.1 ∧ Top b.2 b.1 ∧ Top c.2 c.1 ∧ Top d.2 d.1 ∧
      a.1 ≤ b.1 ∧ b.1 ≤ c.1 ∧ c.1 ≤ d.1 ∧
      (a.2.cells ++ (b.2.cells ++ (c.2.cells ++ d.2.cells))).Perm L := by
  obtain ⟨ps,h,f,p⟩ := plain
  have sort := List.pairwise_mergeSort (le:=earlier)
    (by intro a b c;simp [earlier];omega) (by intro a b;simp [earlier];omega) ps
  have perm := List.mergeSort_perm ps earlier
  have extract (l : List Pair9) (g : l.length=4) : ∃ a b c d, l=[a,b,c,d] := by
    cases l with
    | nil => simp at g
    | cons a l =>
      cases l with
      | nil => simp at g
      | cons b l =>
        cases l with
        | nil => simp at g
        | cons c l =>
          cases l with
          | nil => simp at g
          | cons d l =>
            have : l=[] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at g;omega)
            subst l;exact ⟨a,b,c,d,rfl⟩
  obtain ⟨a,b,c,d,e⟩ := extract _ (perm.length_eq.trans h)
  rw [e] at perm sort
  have q := (perm.flatMap_right paint).trans p
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,paint] at q
  have t (x : Pair9) (hx : x ∈ [a,b,c,d]) := f x (perm.mem_iff.mp hx)
  simp [earlier] at sort
  exact ⟨a,b,c,d,t a (by simp),t b (by simp),t c (by simp),t d (by simp),
    by omega,by omega,by omega,q⟩

variable {L R C : List V} {u v : Totals} {c : Nat}
theorem impossible (a : Side L u) (b : Side R v) (h : Middle C c)
    (target : Target u v c) (nd : L.Nodup) (cov : Covers (L ++ (rev R ++ C))) : False := by
  obtain ⟨n,d,big,t,leak⟩ := target
  obtain ⟨l,z,resting⟩ := isolate b h t leak
  obtain ⟨i,j,k,m,A,B,D,E,ij,jk,km,p⟩ := fourGroups (n ▸ a.plain d)
  have nr := p.nodup_iff.mpr nd
  have n1 := nr.filter (onRow 0)
  simp only [List.filter_append] at n1
  change (row0 i.2 ++ (row0 j.2 ++ (row0 k.2 ++ row0 m.2))).Nodup at n1
  have n2 := (List.nodup_append.mp n1).2.1
  have n3 := (List.nodup_append.mp n2).2.1
  rw [← List.append_assoc] at n1 n2
  apply obstruction (l:=l) (z:=z) A B D E ij jk km (List.nodup_append.mp n1).1
    (List.nodup_append.mp n2).1 n3
  · have y := (p.countP_eq (onRow 0)).trans a.edge
    simp only [List.filter_append,List.length_append,List.countP_eq_length_filter] at y
    unfold row0
    unfold onRow at y
    omega
  intro y hy fy
  rcases List.mem_append.mp (cov y hy fy) with r|r
  · have w := p.mem_iff.mpr r
    simp only [List.mem_append] at w
    exact w.imp_right (fun g => g.imp_right (fun e => e.imp_right Or.inl))
  exact .inr (.inr (.inr (.inr (resting _ r))))

theorem reject (a : Side L u) (b : Side R v) (h : Hub C c)
    (nine : u.n+v.n+c=9) (perm : (L ++ (rev R ++ C)).Perm board) : False := by
  have nd := perm.nodup_iff.mpr (hp_nd _ _)
  rcases selectSide a b h nine perm with e|e
  · apply impossible a b h.1 e (List.nodup_append.mp nd).1
    intro y hy fy
    exact perm.mem_iff.mpr (fill (by unfold Fits;dsimp;omega))
  have rn := (List.nodup_append.mp (List.nodup_append.mp nd).2.1).1
  have nr := nodupSpin (L:=rev R) rn
  rw [twiceL] at nr
  apply impossible b a h.2 e nr
  intro y hy fy
  have old : rot (y,1) ∈ L ++ (rev R ++ C) :=
    perm.mem_iff.mpr (fill (rotfit (by unfold Fits;dsimp;omega)))
  have now : (y,1) ∈ rev (L ++ (rev R ++ C)) :=
    List.mem_map.mpr ⟨_,old,twice _⟩
  rw [app,app,twiceL] at now
  exact (moveFront R (rev L) (rev C)).mem_iff.mp now

theorem ten {k : Nat} (a : Attain 9 32 k) : 10 ≤ k := by
  obtain ⟨ts,p,rfl⟩ := a
  apply Nat.le_of_not_gt
  intro few
  obtain ⟨len,f⟩ := nine (hp_nd _ _) (by rw [hp_size]) p (by omega)
  have valid (t : Tree) (e : t ∈ ts) : Valid t :=
    ⟨valid_stacks (hp_nd _ _) p _ e,(f _ e).1,member_fits p e⟩
  obtain ⟨L,R,C,u,v,c,x,y,h,m,perm⟩ := groups ts valid
  exact reject x y h (m.trans len) (perm.trans (conserve p))

theorem minimum : Attain 9 32 10 ∧ ∀ k, Attain 9 32 k → 10 ≤ k :=
  ⟨upper9,fun _ => ten⟩
#print axioms minimum
end Hex.Bands
