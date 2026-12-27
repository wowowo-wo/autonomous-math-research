import R010Merge
namespace Sweeps
open Classical
variable {n : Nat} {I : Type} {t f g : X n → X n} (B : Bank I t)
include B in
theorem Bank.synthesize (pack : Pack I f) : Built t f := by
 obtain ⟨g,hg,ho,hb⟩ := B.start pack
 let L := (tableOf n).flatMap fun x => (tableOf n).map fun y => (x,y)
 obtain ⟨h,hg,ho,hb,he⟩ := B.unify hg ho hb L
 have all : ∀ x y, f x = f y → h x = h y :=
   fun x y => he (x,y) (List.mem_flatMap.mpr
     ⟨x,tableFull x,List.mem_map.mpr ⟨y,tableFull y,rfl⟩⟩)
 let R := fun x y => ∃ z, h z=x ∧ f z=y
 have rel : Relation R := by
   constructor
   · rintro _ _ _ ⟨x,rfl,rfl⟩ ⟨y,eq,rfl⟩;exact ho eq.symm
   · rintro _ _ _ ⟨x,rfl,rfl⟩ ⟨y,rfl,eq⟩;exact all x y eq.symm
 obtain ⟨p,hp,ext⟩ := extend rel
 have eq : f = fun s => p (h s) := funext (fun s => (ext _ _ ⟨s,rfl,rfl⟩).symm)
 rw [eq]
 rcases hp.2 with even|odd
 · exact .cat hg (.perm even)
 · have d : p (B.hole B.first) ≠ p (B.hole B.second) :=
      fun e => B.distinct (B.disjoint (hp.1 e))
   have final := Built.cat hg (Built.perm (odd _ _ d))
   have restore : (fun x => exchange (p (B.hole B.first)) (p (B.hole B.second)) (p (h x))) =
       (fun x => p (h x)) := by
     funext x
     have ne : ∀ i, p (h x) ≠ p (B.hole i) := fun i e => hb i x (hp.1 e)
     simp [exchange,ne]
   rw [restore] at final
   exact final

theorem EvenPerm.rightInv (e : EvenPerm f) : ∃ p : X n → X n, ∀ x, f (p x)=x := by
 induction e with
 | identity => exact ⟨id,fun _ => rfl⟩
 | add _ a b c d _ _ ih =>
   obtain ⟨p,ep⟩ := ih
   exact ⟨fun x => p (exchange a b (exchange c d x)),fun x => by simp [ep]⟩

include B in
theorem Bank.iffBuilt : Built t f ↔ EvenPerm f ∨ Pack I f := by
 constructor
 · intro gen
   induction gen with
   | perm e => exact Or.inl e
   | tie => exact Or.inr ⟨B.slot, B.inj, B.tie⟩
   | @cat p q _ _ hp hq =>
     rcases hp with even|⟨a,ai,ae⟩
     · rcases hq with e|⟨b,bi,be⟩
       · exact Or.inl (even.cat e)
       obtain ⟨v,hv⟩ := even.rightInv
       refine Or.inr ⟨fun i u => v (b i u),?_,?_⟩
       · intro i a j c eq
         apply bi;have h := congrArg p eq;simpa only [hv] using h
       · intro i;dsimp only;rw [hv,hv,be]
     exact Or.inr ⟨a,ai,fun i => congrArg q (ae i)⟩
 · rintro (e|h)
   · exact .perm e
   exact B.synthesize h
#print axioms Bank.iffBuilt
end Sweeps
