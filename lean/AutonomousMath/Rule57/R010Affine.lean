import R010Pulse
namespace Sweeps
open Classical
variable {n : Nat} {hn : 4 ≤ n}
theorem conjugate {x y z : Bits n} {f : Bits n → Bits n}
    (hf : Builds hn f) (inv : ∀ s, f (f s) = s)
    (h : Builds hn (cycle (f x) (f y) (f z))) : Builds hn (cycle x y z) := by
 apply ((hf.thenDo h).thenDo hf).eq
 funext s
 have eq : ∀ t, f s = f t ↔ s=t := by
   intro t;constructor
   · intro he;rw [←inv s,he,inv]
   · intro he;rw [he]
 simp only [cycle,eq];split <;> grind

def mix (test : Bits n → Bool) (mask : Bits n) (s : Bits n) : Bits n :=
 fun z => xor (s z) (test s && mask z)

theorem mixInv {test : Bits n → Bool} {mask : Bits n}
   (stable : ∀ s, test (mix test mask s) = test s) : ∀ s, mix test mask (mix test mask s) = s := by
 intro s;funext z;change xor _ (test (mix test mask s) && _) = _
 rw [stable];simp [mix]

theorem buildMix (hn : 4 ≤ n) (test : Bits n → Bool) (mask : Bits n)
   (available : ∀ i, mask i = true → Builds hn (gate i test))
   (stable : ∀ i, mask i = true → ∀ s, test (gate i test s) = test s) :
   Builds hn (mix test mask) := by
 let choose := fun l : List (Fin n) => fun z => decide (z ∈ l) && mask z
 have aux : ∀ l : List (Fin n), l.Nodup → Builds hn (mix test (choose l)) := by
   intro l;induction l with
   | nil =>
     intro _
     exact ⟨0,id,⟨[],rfl,by simp,fun _ => rfl⟩,by intro s;funext z;simp [mix,choose]⟩
   | cons i l ih =>
     intro nd
     obtain ⟨ne,nodup⟩ := List.nodup_cons.mp nd
     cases e : mask i with
     | false =>
       apply (ih nodup).eq
       funext s z
       by_cases h : z=i
       · subst z;simp [mix,choose,e]
       simp [mix,choose,h]
     | true =>
       apply ((available i e).thenDo (ih nodup)).eq
       funext s z
       change _ = xor (gate i test s z) (test (gate i test s) && _)
       rw [stable i e s]
       by_cases h : z=i
       · subst z;simp [mix,choose,e,gate,ne]
       simp [mix,choose,h,gate]
 apply (aux (List.finRange n) (List.nodup_finRange n)).eq
 funext s z;simp [mix,choose]

def translate (x : Bits n) := mix (fun _ => true) (fun z => !x z)
theorem buildTranslate (hn : 4 ≤ n) (x : Bits n) : Builds hn (translate x) :=
 buildMix hn _ _ (fun i _ => buildInv hn i) (fun _ _ _ => rfl)
theorem translateTwice (x s : Bits n) : translate x (translate x s) = s :=
 mixInv (fun _ => rfl) s
theorem makeOne (x : Bits n) : translate x x = one := by
 funext i;simp [translate,mix,one]

def whenOff (i : Fin n) (y : Bits n) := mix (fun s => !s i) (fun z => decide (z ≠ i) && !y z)
theorem buildOff (hn : 4 ≤ n) (i : Fin n) (y : Bits n) : Builds hn (whenOff i y) := by
 apply buildMix
 · intro z h
   have ne : z ≠ i := by intro e;subst z;simp at h
   have a := buildInv hn i
   apply ((a.thenDo (buildCnot hn z i ne)).thenDo a).eq
   funext s u
   by_cases k : u=i
   · subst u;simp [gate,Ne.symm ne]
   simp [gate,k]
 · intro z h s
   have ne : z ≠ i := by intro e;subst z;simp at h
   simp [gate,Ne.symm ne]
theorem offTwice (i : Fin n) (y s : Bits n) : whenOff i y (whenOff i y s) = s := by
 apply mixInv
 intro t;simp [mix]
theorem unchanged (i : Fin n) (y s : Bits n) (h : s i = true) : whenOff i y s = s := by
 funext z;simp [whenOff,mix,h]
theorem simplifyOff (i : Fin n) (y : Bits n) (h : y i = false) :
    whenOff i y y = invBit i one := by
 funext z
 by_cases e : z=i
 · subst z;simp [whenOff,mix,gate,one,h]
 simp [whenOff,mix,gate,one,h,e]
end Sweeps
