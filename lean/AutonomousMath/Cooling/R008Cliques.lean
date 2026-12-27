import R008Strip
namespace Cooling64.Strip
open Cooling63

variable (p : Params)

def n := p.m+1-p.s
def ix (x : Nat) := if x=p.m then p.m-p.s-1 else
  if x ≤ 3*p.s then (2*x-1)/3 else x-p.s-1

theorem ixBound (x : Nat) (bd : x ≤ p.m) : ix p x < n p-1 := by
  have := p.ok
  have := p.size
  have := p.pos
  unfold ix n
  split
  · omega
  split <;> omega

theorem cluster (x y : Nat) (xy : x<y) (bd : y ≤ p.m) (eq : ix p x=ix p y) :
    y=x+1 ∧ ¬Top p x ∧ (Top p y → TriAt p y) := by
  have := p.ok
  have := p.size
  have := p.pos
  have residue (z : Nat) : ((2*z-1)/3 = 2*(z/3)-1 ∧ z%3=0) ∨
      ((2*z-1)/3=2*(z/3) ∧ z%3=1) ∨ ((2*z-1)/3=2*(z/3)+1 ∧ z%3=2) := by
    rcases (show z%3=0 ∨ z%3=1 ∨ z%3=2 by omega) with a|a|a
    · left; omega
    · right; left; omega
    · right; right; omega
  have u := residue x
  have v := residue y
  unfold ix at eq
  unfold Top TriAt
  rw [ite_eq_right (show x ≠ p.m by omega)] at eq
  split at eq <;> split at eq <;> try split at eq
  all_goals omega

theorem sameR (a b : Point p) (eq : R p a=R p b) : Dist p a b ≤ 1 := by
  obtain ⟨la,_,_,fa,_⟩ := shape p a
  obtain ⟨lb,_,_,fb,_⟩ := shape p b
  by_cases f : F p a=F p b
  · have e : a=b := Subtype.ext (Prod.ext eq f)
    rw [e,(zero p _ _).mpr rfl]; omega
  unfold Dist; split <;> omega

theorem before (a b : Point p) (lt : R p a<R p b) (e : ix p (R p a)=ix p (R p b)) :
    Dist p a b ≤ 1 := by
  obtain ⟨la,_,_,fa,_,_,ta⟩ := shape p a
  obtain ⟨lb,_,mb,fb,_,_,tb⟩ := shape p b
  obtain ⟨step,na,bt⟩ := cluster p _ _ lt mb e
  have zero : F p a=0 := ta.resolve_right (fun h => na h.2)
  have cut : L p b + F p b ≤ R p b := by
    unfold L
    rcases tb with h | ⟨h,t⟩
    · split <;> omega
    rw [ite_eq_left (bt t)]; omega
  unfold Dist; split <;> omega

theorem clique (a b : Point p) (e : ix p (R p a)=ix p (R p b)) :
    Dist p a b ≤ 1 := by
  by_cases ab : R p a=R p b
  · exact sameR p a b ab
  by_cases lt : R p a<R p b
  · exact before p a b lt e
  rw [sym]; exact before p b a (by omega) e.symm

theorem upper : Upper (graph p).d (n p) := by
  intro q f w
  let g := fun i => ix p (R p (f i))
  have sep (i j : Nat) (ij : i<j) (jq : j<q-1) : g i ≠ g j := by
    intro e
    have := w i j ij (by omega)
    change min j (q-2) < i + Dist p (f i) (f j) at this
    have := clique p _ _ e
    omega
  have bd (i : Nat) : g i < n p-1 := ixBound p _ (f i).property.1
  let z := fun i => (⟨g i,bd i⟩ : Fin (n p-1))
  have h : q-1 ≤ n p-1 := by
    apply pigeon (N:=n p-1) (q:=q-1)
      (X:=Fin (n p-1)) ⟨Fin.val,fun i => i.isLt,fun _ _ => Fin.ext⟩ z
    intro i j iq jq e
    have eq : g i=g j := congrArg Fin.val e
    by_cases l : i<j
    · exact False.elim (sep i j l jq eq)
    by_cases l : j<i
    · exact False.elim (sep j i l iq eq.symm)
    omega
  have := bd 0
  omega

theorem finite : CoverBound (V:=Point p) (2*p.m+2) := by
  refine ⟨fun x => 2*R p x+F p x,?_,?_⟩
  · intro x; dsimp only; have := shape p x; omega
  intro a b e
  dsimp only at e
  have := shape p a
  have := shape p b
  exact Subtype.ext (Prod.ext (show R p a=R p b by omega) (show F p a=F p b by omega))

#print axioms upper
end Cooling64.Strip
