import R008Cliques
namespace Cooling64.Strip
open Cooling63

variable (p : Params)

def target (i : Nat) :=
  if i<2 then 0 else if i+1 ≥ p.m ∨ (i+2=p.m ∧ p.m+1=3*p.s) then p.m
  else if i<3*p.s ∧ i%3=1 then i else i+1

theorem bd (i : Nat) : target p i ≤ p.m := by
  unfold target; split
  · omega
  split
  · omega
  split <;> omega

def site (x : Nat) (h : x ≤ p.m) : Point p :=
  ⟨(x,if Top p x then 1 else 0),h,by
    change (if Top p x then 1 else 0)=0 ∨ (if Top p x then 1 else 0)=1 ∧ Top p x
    split <;> simp_all⟩

def pt (i : Nat) := site p (target p i) (bd p i)

theorem shapePt (i : Nat) (_hi : i≤p.m) :
    (i<2 ∧ R p (pt p i)=0 ∧ F p (pt p i)=0 ∧ L p (pt p i)=0) ∨
    (i≥2 ∧ (i+1≥p.m ∨ (i+2=p.m ∧ p.m+1=3*p.s)) ∧
       R p (pt p i)=p.m ∧ F p (pt p i)=0 ∧ L p (pt p i)=p.m) ∨
    (i≥2 ∧ i+1<p.m ∧ R p (pt p i)<p.m ∧
      F p (pt p i)=1 ∧ i≤L p (pt p i) ∧ i≤R p (pt p i) ∧
      ((i<3*p.s ∧ i%3=1 ∧ R p (pt p i)=i) ∨
       ((i≥3*p.s ∨ i%3≠1) ∧ R p (pt p i)=i+1))) := by
  have sz := p.size
  have ok := p.ok
  dsimp only [L,R,F,pt,site]
  by_cases a : i<2
  · left
    have e : target p i = 0 := by simp [target,a]
    simp [e,a, Top,TriAt]
  right
  by_cases b : i+1≥p.m ∨ (i+2=p.m ∧ p.m+1=3*p.s)
  · left
    have e : target p i=p.m := by simp [target,a,b]
    have no : ¬Top p p.m := by unfold Top; omega
    simp [e,no,b,show i≥2 by omega]
  right
  by_cases c : i<3*p.s ∧ i%3=1
  · have e : target p i=i := by simp [target,a,b,c]
    have yes : Top p i := by unfold Top; omega
    have no : ¬TriAt p i := by unfold TriAt; omega
    simp [e,yes,no]; omega
  have e : target p i=i+1 := by simp [target,a,b,c]
  have yes : Top p (i+1) := by unfold Top; omega
  by_cases h : TriAt p (i+1) <;> simp [e,yes,h] <;> omega

theorem apart (i j : Nat) (ij : i<j) (jm : j ≤ p.m) (ne : pt p i ≠ pt p j) :
    min j (p.m-1) < i + Dist p (pt p i) (pt p j) := by
  have u := shapePt p i (by omega)
  have v := shapePt p j jm
  have diff : R p (pt p i) ≠ R p (pt p j) := by
    intro eq
    change target p i=target p j at eq
    apply ne; apply Subtype.ext; dsimp only [pt,site]; rw [eq]
  rw [Dist,ite_eq_right ne]
  omega

variable {W : Type} [DecidableEq W] (H : W → W → Prop) [DecidableRel H]
def second (a b c : W) (i : Nat) :=
  if i=p.m then c else if i<3*p.s ∧ i%3=1 then b else a

theorem same (a b c : W) (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (hab : ¬H a b) (hac : ¬H a c) (i j : Nat) (ij : i<j) (jm : j ≤ p.m)
    (e : pt p i=pt p j) :
    min j (p.m-1) < i + lex (graph p) H (pt p i,second p a b c i)
      (pt p j,second p a b c j) := by
  have h := shapePt p i (by omega)
  have k := shapePt p j jm
  have size := p.size
  have pos := p.pos
  have eq : R p (pt p i) = R p (pt p j) := congrArg (R p) e
  have pat : (j=i+1 ∧ ¬(i<3*p.s ∧ i%3=1) ∧ j<3*p.s ∧ j%3=1) ∨
      (j=p.m ∧ ((j=i+2 ∧ ¬(i<3*p.s ∧ i%3=1)) ∨ j=i+1)) := by omega
  simp only [lex,e,ite_true,second,ite_eq_right (show i ≠ p.m by omega)]
  by_cases last : j=p.m
  · rw [ite_eq_left last]
    by_cases snd : i<3*p.s ∧ i%3=1
    · simp [snd,bc]; split <;> omega
    simp [snd,ac,hac]; omega
  have na : ¬(i<3*p.s ∧ i%3=1) := by omega
  have b2 : j<3*p.s ∧ j%3=1 := by omega
  simp [last,na,b2,ab,hab]
  omega

theorem productValue (fork : Fork H) : Value (ProductNear (graph p) H) (p.m+1) := by
  obtain ⟨a,b,c,ab,ac,bc,hab,hac⟩ := fork
  apply (value_iff (productMetric (graph p) H (geo p)) _).mpr
  constructor
  · intro q f w
    by_cases tiny : q≤1
    · omega
    have far := w 0 (q-1) (by omega) (by omega)
    have size := p.size
    have diam (x y : Point p) : Dist p x y ≤ p.m := by
      have := shape p x
      have := shape p y
      unfold Dist; split <;> omega
    have bd : lex (graph p) H (f 0) (f (q-1)) ≤ p.m :=
      (lex_formula _ _ _ _ _).mpr ⟨diam _ _,fun _ => Or.inl (by omega)⟩
    omega
  refine ⟨fun i => (pt p i,second p a b c i),?_⟩
  intro i j ij jm
  rw [show p.m+1-2=p.m-1 by omega]
  by_cases e : pt p i=pt p j
  · exact same p H a b c ab ac bc hab hac i j ij (by omega) e
  simp only [lex,ite_eq_right e]
  exact apart p i j ij (by omega) e

#print axioms productValue
end Cooling64.Strip
