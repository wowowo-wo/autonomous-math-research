import R010Extension
namespace Sweeps
open Classical
variable {n : Nat} {I : Type}
-- All collisions of the fixed tie map occur in the indicated disjoint pairs.
structure Bank (I : Type) (t : X n → X n) where
 slot : I → Bool → X n
 inj : ∀ ⦃i a j b⦄, slot i a = slot j b → i=j ∧ a=b
 tie : ∀ i, t (slot i false) = t (slot i true)
 exactPairs : ∀ ⦃x y⦄, t x = t y → x ≠ y → ∃ i,
    (x=slot i false ∧ y=slot i true) ∨ (x=slot i true ∧ y=slot i false)
 hole : I → X n
 disjoint : Inject hole
 missing : ∀ i x, t x ≠ hole i
 first : I
 second : I
 distinct : first ≠ second

def Pack (I : Type) (f : X n → X n) :=
 ∃ a : I → Bool → X n, (∀ ⦃i b j c⦄, a i b = a j c → i=j ∧ b=c) ∧
    ∀ i, f (a i false) = f (a i true)

inductive Built (t : X n → X n) : (X n → X n) → Prop where
 | perm {p} : EvenPerm p → Built t p
 | tie : Built t t
 | cat {p q} : Built t p → Built t q → Built t (fun s => q (p s))

variable {t f g : X n → X n} (B : Bank I t)
include B in
theorem Bank.after {p : X n → X n} (hp : Chain p) :
    Built t (fun s => t (p s)) := by
 rcases hp.2 with even|odd
 · exact .cat (.perm even) .tie
 · have h : B.slot B.first false ≠ B.slot B.first true := fun e => Bool.false_ne_true (B.inj e).2
   have he : (fun x => t (p x)) = fun x =>
       t (exchange (B.slot B.first false) (B.slot B.first true) (p x)) := by
     funext x;unfold exchange;split
     · rename_i e;rw [e,B.tie]
     · split
       · rename_i e;rw [e,B.tie]
       · rfl
   rw [he]; exact .cat (.perm (odd _ _ h)) .tie

def Good (f g : X n → X n) :=
 ∀ ⦃x y⦄, g x = g y → f x = f y
def Gap (B : Bank I t) (g : X n → X n) := ∀ i x, g x ≠ B.hole i

theorem Bank.start (h : Pack I f) :
    ∃ g, Built t g ∧ Good f g ∧ Gap B g := by
 obtain ⟨a,inj,tie⟩ := h
 let R := fun x y => ∃ i b, x=a i b ∧ y=B.slot i b
 have rel : Relation R := by
   constructor
   · rintro _ _ _ ⟨i,b,rfl,rfl⟩ ⟨j,c,e,rfl⟩
     obtain ⟨rfl,rfl⟩ := inj e;rfl
   · rintro _ _ _ ⟨i,b,rfl,rfl⟩ ⟨j,c,rfl,e⟩
     obtain ⟨rfl,rfl⟩ := B.inj e;rfl
 obtain ⟨p,hp,he⟩ := extend rel
 have inv : ∀ i b x, p x = B.slot i b → x = a i b :=
   fun i b x e => hp.1 (e.trans (he _ _ ⟨i,b,rfl,rfl⟩).symm)
 refine ⟨_,B.after hp,?_,fun i _ => B.missing i _⟩
 intro x y h
 by_cases eq : p x=p y
 · rw [hp.1 eq]
 obtain ⟨i,⟨a1,b1⟩|⟨a1,b1⟩⟩ := B.exactPairs h eq
 · rw [inv _ _ _ a1,inv _ _ _ b1];exact tie i
 · rw [inv _ _ _ a1,inv _ _ _ b1];exact (tie i).symm
end Sweeps
