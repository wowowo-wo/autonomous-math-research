import R010Affine
namespace Sweeps
open Classical
variable {n : Nat} {hn : 4 ≤ n}

theorem injInv {f : Bits n → Bits n} (inv : ∀ s, f (f s) = s)
    {x y : Bits n} (e : x ≠ y) : f x ≠ f y := by
 intro h;apply e;rw [←inv x,h,inv]

theorem twoFixed (hn : 4 ≤ n) (i : Fin n) (z : Bits n)
    (nz : z ≠ one) (ne : z ≠ invBit i one) :
    Builds hn (cycle one (invBit i one) z) := by
 have ex : ∃ j, i ≠ j ∧ z j = false := by
   apply Classical.byContradiction;intro bad
   have rest : ∀ j, i ≠ j → z j = true := by
     intro j h;cases e : z j with
     | false => exact False.elim (bad ⟨j,h,e⟩)
     | true => rfl
   cases e : z i with
   | true =>
     apply nz;funext j
     by_cases h : i=j
     · subst j;exact e
     exact rest j h
   | false =>
     apply ne;funext j
     by_cases h : i=j
     · subst j;simpa [gate,one] using e
     simp [gate,one,Ne.symm h,rest _ h]
 obtain ⟨j,h,e⟩ := ex
 apply conjugate (buildOff hn j z) (offTwice j z)
 rw [unchanged _ _ one rfl,unchanged _ _ (invBit i one) (by simp [gate,one,Ne.symm h]),
     simplifyOff j z e]
 exact corner hn h

theorem oneFixed (hn : 4 ≤ n) (y z : Bits n)
    (ny : y ≠ one) (nz : z ≠ one) (ne : z ≠ y) :
    Builds hn (cycle one y z) := by
 have ex : ∃ i, y i = false := by
   apply Classical.byContradiction;intro bad
   apply ny;funext i;cases h : y i with
   | false => exact False.elim (bad ⟨i,h⟩)
   | true => rfl
 obtain ⟨i,h⟩ := ex
 apply conjugate (buildOff hn i y) (offTwice i y)
 have hz := injInv (offTwice i y) nz
 have he := injInv (offTwice i y) ne
 rw [unchanged i y one rfl] at hz ⊢
 rw [simplifyOff i y h] at he ⊢
 exact twoFixed hn i _ hz he

theorem buildCycle (hn : 4 ≤ n) (x y z : Bits n)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    Builds hn (cycle x y z) := by
 apply conjugate (buildTranslate hn x) (translateTwice x)
 have hy := injInv (translateTwice x) (Ne.symm xy)
 have hz := injInv (translateTwice x) (Ne.symm xz)
 rw [makeOne] at hy hz ⊢
 exact oneFixed hn _ _ hy hz (injInv (translateTwice x) (Ne.symm yz))

theorem idle (hn : 4 ≤ n) : Builds hn id := ⟨0,id,⟨[],rfl,by simp,fun _ => rfl⟩,fun _ => rfl⟩
theorem adjacent (hn : 4 ≤ n) (x y z : Bits n) (xy : x ≠ y) (xz : x ≠ z) :
    Builds hn (fun s => exchange x z (exchange x y s)) := by
 by_cases h : y=z
 · subst z;apply (idle hn).eq;funext s; simp
 apply (buildCycle hn x y z xy xz h).eq
 funext s; unfold cycle exchange;grind

theorem pairSwaps (hn : 4 ≤ n) (a b c d : Bits n) (ab : a ≠ b) (cd : c ≠ d) :
    Builds hn (fun s => exchange c d (exchange a b s)) := by
 by_cases h : a=c
 · subst c;exact adjacent hn a b d ab cd
 have h₁ := adjacent hn a b c ab h
 have h₂ := adjacent hn c a d (Ne.symm h) cd
 apply (h₁.thenDo h₂).eq
 funext s
 have comm : exchange c a = exchange a c := by funext x;unfold exchange;grind
 rw [comm,exchange_twice]

-- An even permutation is a product of an even number of transpositions.
inductive EvenPerm : (Bits n → Bits n) → Prop where
 | identity : EvenPerm id
 | add {f : Bits n → Bits n} : EvenPerm f →
    ∀ a b c d, a ≠ b → c ≠ d →
       EvenPerm (fun s => exchange c d (exchange a b (f s)))

theorem evenSweeps (hn : 4 ≤ n) {f : Bits n → Bits n} (h : EvenPerm f) : Builds hn f := by
 induction h with
 | identity => exact idle hn
 | add _ a b c d ab cd ih => exact ih.thenDo (pairSwaps hn a b c d ab cd)

theorem strictRealization (hn : 4 ≤ n) {f : Bits n → Bits n} (h : EvenPerm f) :
    ∃ W : List (List Nat), (∀ w ∈ W, Full (ring n hn) w) ∧
    ∀ s, trim (W.flatten.foldl (step (ring n hn)) s) = f (trim s) := by
 obtain ⟨_,_,⟨w,_,e,q⟩,u⟩ := evenSweeps hn h
 exact ⟨w,e,fun s => by rw [q,u]⟩
#print axioms strictRealization
end Sweeps
