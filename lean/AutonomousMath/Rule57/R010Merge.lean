import R010Bank
namespace Sweeps
open Classical
variable {n : Nat} {I : Type} {t f g : X n → X n} (B : Bank I t)
def Together (f g : X n → X n) :=
 ∀ ⦃x y⦄, f x = f y → g x = g y
theorem Bank.merge (gen : Built t g) (good : Good f g) (gap : Gap B g)
    (x y : X n) (co : f x = f y) :
    ∃ h, Built t h ∧ Good f h ∧ Gap B h ∧ Together g h ∧ h x = h y := by
 by_cases same : g x=g y
 · exact ⟨_,gen,good,gap,fun _ _ e => e,same⟩
 let R := fun u v =>
   (u=g x ∧ v=B.slot B.first false) ∨ (u=g y ∧ v=B.slot B.first true) ∨
     ∃ i, i ≠ B.first ∧ u=B.hole i ∧ v=B.slot i true
 have rel : Relation R := by
   constructor
   · rintro _ _ _ (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨i,_,rfl,rfl⟩)
        (⟨e,rfl⟩|⟨e,rfl⟩|⟨j,_,e,rfl⟩)
     · rfl
     · contradiction
     · exact False.elim (gap _ _ e)
     · exact False.elim (same e.symm)
     · rfl
     · exact False.elim (gap _ _ e)
     · exact False.elim (gap _ _ e.symm)
     · exact False.elim (gap _ _ e.symm)
     · rw [B.disjoint e]
   · rintro _ _ _ (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨i,ni,rfl,rfl⟩)
        (⟨rfl,e⟩|⟨rfl,e⟩|⟨j,nj,rfl,e⟩)
     all_goals first | rfl | (obtain ⟨e1,e2⟩ := B.inj e;grind)
 obtain ⟨p,hp,he⟩ := extend rel
 have hx : p (g x) = B.slot B.first false := he _ _ (Or.inl ⟨rfl,rfl⟩)
 have hy : p (g y) = B.slot B.first true := he _ _ (Or.inr (Or.inl ⟨rfl,rfl⟩))
 refine ⟨_,.cat gen (B.after hp),?_,fun i _ => B.missing i _,?_,?_⟩
 · have joined : ∀ i u v, p (g u) = B.slot i false → p (g v) = B.slot i true → f u = f v := by
     intro i u v a b
     by_cases hi : i=B.first
     · subst i
       exact (good (hp.1 (a.trans hx.symm))).trans (co.trans (good (hp.1 (hy.trans b.symm))))
     have missing := he _ _ (Or.inr (Or.inr ⟨i,hi,rfl,rfl⟩))
     exact False.elim (gap i v (hp.1 (b.trans missing.symm)))
   intro u v e
   by_cases eq : p (g u)=p (g v)
   · exact good (hp.1 eq)
   obtain ⟨i,⟨a,b⟩|⟨a,b⟩⟩ := B.exactPairs e eq
   · exact joined i _ _ a b
   · exact (joined i _ _ b a).symm
 · intro u v e;dsimp only;rw [e]
 · rw [hx,hy,B.tie]

theorem Bank.unify (gen : Built t g) (good : Good f g) (gap : Gap B g)
    (L : List (X n × X n)) :
    ∃ h, Built t h ∧ Good f h ∧ Gap B h ∧
      ∀ e ∈ L, f e.1 = f e.2 → h e.1 = h e.2 := by
 induction L with
 | nil => exact ⟨_,gen,good,gap,by simp⟩
 | cons e l ih =>
   obtain ⟨h,hg,ho,hb,he⟩ := ih
   by_cases eq : f e.1=f e.2
   · obtain ⟨q,qg,qo,qb,qt,qm⟩ := B.merge hg ho hb _ _ eq
     refine ⟨q,qg,qo,qb,?_⟩
     intro u hu co
     rcases List.mem_cons.mp hu with rfl|hm
     · exact qm
     exact qt (he u hm co)
   · refine ⟨h,hg,ho,hb,?_⟩
     intro u hu co
     rcases List.mem_cons.mp hu with rfl|hm
     · contradiction
     exact he u hm co
end Sweeps
