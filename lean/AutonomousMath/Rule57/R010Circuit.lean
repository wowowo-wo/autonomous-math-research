import R010Gates
import Std
namespace Sweeps
variable {n : Nat} {hn : 4 ≤ n}
abbrev Bits (n : Nat) := Fin n → Bool
def trim (s : State) : Bits n := fun i => s i.val
def Builds (hn : 4 ≤ n) (f : Bits n → Bits n) : Prop :=
 ∃ k F, Does (ring n hn) k F ∧ ∀ s, trim (F s) = f (trim s)

variable {f g : Bits n → Bits n}
theorem Builds.thenDo (hf : Builds hn f) (hg : Builds hn g) : Builds hn (fun s => g (f s)) := by
 obtain ⟨k,F,a,b⟩ := hf
 obtain ⟨m,H,c,d⟩ := hg
 exact ⟨_,_,seq a c, fun s => by rw [d,b]⟩

def gate (i : Fin n) (cond : Bits n → Bool) (s : Bits n) : Bits n :=
 fun j => if j=i then xor (s j) (cond s) else s j
abbrev invBit (i : Fin n) := gate i (fun _ => true)
abbrev cnot (i j : Fin n) := gate i (fun s => s j)
abbrev ccnot (i j k : Fin n) := gate i (fun s => s j && s k)

theorem buildInv (hn : 4 ≤ n) (i : Fin n) : Builds hn (invBit i) := by
 refine ⟨_,_,(basicGates hn _ i.isLt).1,?_⟩
 intro s; funext j; simp [trim,toggle,gate,Fin.val_inj];grind

theorem buildNext (hn : 4 ≤ n) (i j : Fin n) (h : nextSite n i.val = j.val) :
    Builds hn (cnot i j) := by
 refine ⟨_,_,(basicGates hn _ i.isLt).2.1,?_⟩
 intro s; funext z
 by_cases e : z=i
 · subst z;cases u : s j.val <;> simp [trim,controlled,gate,h,u]
 · simp [trim,controlled,gate,h,e,Fin.val_inj]

theorem buildSeed (hn : 4 ≤ n) :
    Builds hn (ccnot ⟨1,by omega⟩ ⟨0,by omega⟩ ⟨3,by omega⟩) := by
 refine ⟨_,_,(basicGates hn 1 (by omega)).2.2,?_⟩
 intro s;funext z
 have h : nextSite n (nextSite n 1) = 3 := by unfold nextSite;grind
 cases h0 : s 0 <;> cases h3 : s 3 <;> simp [trim,two,gate,h,h0,h3,prev,Fin.ext_iff] <;> grind

theorem Builds.eq (hf : Builds hn f) (e : g = f) : Builds hn g := e.symm ▸ hf

theorem link {a b c : Fin n} (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c)
    (x : Builds hn (cnot a b)) (y : Builds hn (cnot b c)) : Builds hn (cnot a c) := by
 have h := ((x.thenDo y).thenDo x).thenDo y
 apply h.eq
 funext s i
 simp [gate,Ne.symm ab,Ne.symm bc,Ne.symm ac]
 by_cases ha : i=a
 · subst i; simp [ab]
 by_cases hb : i=b
 · subst i;simp [ha]
 simp [ha,hb]

theorem buildUp (hn : 4 ≤ n) (i j : Fin n) (h : i.val < j.val) : Builds hn (cnot i j) := by
 by_cases h1 : i.val+1=j.val
 · apply buildNext;unfold nextSite;split <;> omega
 let b : Fin n := ⟨i.val+1,by omega⟩
 have he : b.val = i.val+1 := rfl
 exact link (b := b) (by omega) (by omega) (by omega)
    (buildNext hn i b (by unfold nextSite;split <;> omega)) (buildUp hn b j (by omega))
termination_by j.val-i.val

theorem buildCnot (hn : 4 ≤ n) (i j : Fin n) (h : i ≠ j) : Builds hn (cnot i j) := by
 by_cases h1 : i.val < j.val
 · exact buildUp hn i j h1
 let a : Fin n := ⟨n-1,by omega⟩
 let b : Fin n := ⟨0,by omega⟩
 have ha : a.val=n-1 := rfl
 have hb : b.val=0 := rfl
 have edge := buildNext hn a b (by unfold nextSite;split <;> omega)
 have first : Builds hn (cnot i b) := by
   by_cases hia : i=a
   · rw [hia];exact edge
   exact link (by omega) (by omega) (by omega) (buildUp hn i a (by omega)) edge
 by_cases hj : j=b
 · rw [hj];exact first
 exact link (by omega) (by omega) h first (buildUp hn b j (by omega))
end Sweeps
