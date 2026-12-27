import R007Dodge
namespace Hidden
variable {V : Type} {G : Arena V}
-- A finite tree presented by its root, parent map, and depths.
structure Tree (G : Arena V) where
 root : V
 parent : V → V
 depth : V → Nat
 level : depth root = 0
 up : ∀ v, v ≠ root → depth v = depth (parent v)+1
 edge : ∀ x y, G.adj x y ↔
   (x ≠ root ∧ parent x = y) ∨ (y ≠ root ∧ parent y = x)
 zeroRadius : ∀ c r, G.catchAt c r ↔ c = r

namespace Tree
variable (T : Tree G)
inductive Below (x : V) : V → Prop
 | self : Below x x
 | down {y : V} : y ≠ T.root → Below x (T.parent y) → Below x y

theorem fromRoot (v : V) : T.Below T.root v := by
 have aux : ∀ k x, T.depth x ≤ k → T.Below T.root x := by
   intro k
   induction k with
   | zero =>
     intro x hx
     by_cases h : x=T.root
     · subst x;exact .self
     · have := T.up x h; omega
   | succ k ih =>
     intro x hx
     by_cases h : x=T.root
     · subst x;exact .self
     · have := T.up x h
       exact .down h (ih _ (by omega))
 exact aux _ v (Nat.le_refl _)

theorem choose {x r : V} (h : T.Below x r) :
    x = r ∨ ∃ y, G.adj x y ∧ T.depth y = T.depth x + 1 ∧ T.Below y r := by
 induction h with
 | self => exact Or.inl rfl
 | @down y ny _ ih =>
   rcases ih with eq|⟨v,adj,d,b⟩
   · exact Or.inr ⟨y,(T.edge x y).mpr (.inr ⟨ny,eq.symm⟩),
       by rw [T.up y ny,eq],.self⟩
   · exact Or.inr ⟨v,adj,d,.down ny b⟩

theorem stays {x r s : V} (h : T.Below x r) (ne : x ≠ r)
    (step : Step G r s) : T.Below x s := by
 rcases step with rfl|a
 · exact h
 rcases (T.edge _ _).mp a with ⟨_,e⟩|⟨nr,e⟩
 · subst s
   cases h with
   | self => contradiction
   | down _ hp => exact hp
 · exact .down nr (by rw [e];exact h)

theorem chase (M : Nat) (bound : ∀ v, T.depth v ≤ M) (h : Nat)
    {x r : V} (b : T.Below x r) (le : M ≤ T.depth x + h) :
    Win G h x r := by
 induction h generalizing x r with
 | zero =>
   rcases T.choose b with e|⟨y,_,d,_⟩
   · exact (T.zeroRadius _ _).mpr e
   · have := bound y;omega
 | succ h ih =>
   rcases T.choose b with e|⟨y,a,d,hy⟩
   · exact winMono G (Nat.zero_le _) (show Win G 0 x r from (T.zeroRadius _ _).mpr e)
   · rw [Win]
     refine Or.inr ⟨y,Or.inr a,?_⟩
     by_cases e : y=r
     · exact Or.inl ((T.zeroRadius _ _).mpr e)
     · exact Or.inr (fun s step => ih (T.stays hy e step) (by omega))

include T in
theorem full : Full G := by
 obtain ⟨M,hm⟩ := boundList (P := fun x k => T.depth x ≤ k)
   (fun _ _ _ h a => Nat.le_trans a h) G.vs (fun x _ => ⟨_,Nat.le_refl _⟩)
 exact ⟨T.root,fun r => ⟨M,T.chase M (fun v => hm v (G.every _)) M (T.fromRoot r) (by omega)⟩⟩

theorem mobile (h : ∃ r, r ≠ T.root) : Mobile G := by
 intro x
 by_cases e : x = T.root
 · subst x
   obtain ⟨r,hr⟩ := h
   rcases T.choose (T.fromRoot r) with eq|⟨v,a,_⟩
   · exact False.elim (hr eq.symm)
   · exact ⟨v,a⟩
 · exact ⟨T.parent x,(T.edge _ _).mpr (Or.inl ⟨e,rfl⟩)⟩

theorem zero (h : ∃ r, r ≠ T.root) :
    ∃ o, ∃ D : Device G o, AlmostSure G D ∧
       ∀ R : Response G, ∀ k, live G R D k ≤ (D.menu.length-1)^k := by
 obtain ⟨o,D,hits⟩ := device G (T.mobile h) T.full
 exact ⟨o,D,guaranteed G hits,tailBound G hits⟩

theorem allTrees : (∀ r, G.catchAt T.root r) ∨
    ∃ o, ∃ D : Device G o, AlmostSure G D := by
 by_cases h : ∃ r, r ≠ T.root
 · obtain ⟨o,D,as,_⟩ := T.zero h
   exact Or.inr ⟨o,D,as⟩
 · exact Or.inl fun r => (T.zeroRadius _ _).mpr (Classical.byContradiction
       (fun hn => h ⟨r,Ne.symm hn⟩))
#print axioms allTrees
end Tree
end Hidden
