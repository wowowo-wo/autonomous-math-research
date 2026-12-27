import R010Circuit
namespace Sweeps
variable {n : Nat} {hn : 4 ≤ n}
def exchange {α : Type} [DecidableEq α] (i j z : α) := if z=i then j else if z=j then i else z
@[simp] theorem exchange_self {α : Type} [DecidableEq α] (i j : α) : exchange i j i = j := by simp [exchange]
@[simp] theorem exchange_twice {α : Type} [DecidableEq α] (i j z : α) :
    exchange i j (exchange i j z) = z := by unfold exchange;grind
theorem exchange_ne {α : Type} [DecidableEq α] (i j : α) {a b : α} (h : a ≠ b) :
    exchange i j a ≠ exchange i j b := by
 intro eq;have := congrArg (exchange i j) eq;simp [h] at this
def wire (i j : Fin n) (s : Bits n) : Bits n := fun z => s (exchange i j z)
theorem buildWire (hn : 4 ≤ n) (i j : Fin n) : Builds hn (wire i j) := by
 by_cases h : i=j
 · subst j
   exact ⟨0,id,⟨[],rfl,by simp,fun _ => rfl⟩,by intro s;funext z; simp [wire,exchange];grind⟩
 have x := buildCnot hn i j h
 have y := buildCnot hn j i (Ne.symm h)
 apply ((x.thenDo y).thenDo x).eq
 funext s z
 by_cases hi : z=i
 · subst z;simp [wire,gate,h,Ne.symm h]
 by_cases hj : z=j
 · subst z;simp [wire,exchange,gate,Ne.symm h];cases s j <;> simp
 simp [wire,gate,exchange,hi,hj]

theorem transfer (u v : Fin n) {i j k : Fin n} (h : Builds hn (ccnot i j k)) :
    Builds hn (ccnot (exchange u v i) (exchange u v j) (exchange u v k)) := by
 have hw := buildWire hn u v
 apply ((hw.thenDo h).thenDo hw).eq
 funext s z
 have eq : exchange u v z = i ↔ z = exchange u v i := by
   constructor
   · intro h; rw [←h,exchange_twice]
   · intro h; rw [h,exchange_twice]
 simp [wire,gate,eq]

theorem buildCC (hn : 4 ≤ n) (i j k : Fin n) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    Builds hn (ccnot i j k) := by
 let a : Fin n := ⟨1,by omega⟩
 let b : Fin n := ⟨0,by omega⟩
 let c : Fin n := ⟨3,by omega⟩
 have h : Builds hn (ccnot a b c) := buildSeed (hn := hn) hn
 have aux : ∀ x y z : Fin n, x ≠ y → x ≠ z → y ≠ z → Builds hn (ccnot x y z) →
      ∀ t, ∃ d e, t ≠ d ∧ t ≠ e ∧ d ≠ e ∧ Builds hn (ccnot t d e) := by
   intro x y z xy xz yz g t
   have f := transfer x t g
   have e1 := exchange_ne x t xy
   have e2 := exchange_ne x t xz
   rw [exchange_self] at e1 e2 f
   exact ⟨_,_,e1,e2,exchange_ne x t yz,f⟩
 obtain ⟨d,e,id',ie,de,hi⟩ := aux a b c (by simp [a,b,Fin.ext_iff]) (by simp [a,c,Fin.ext_iff]) (by simp [b,c,Fin.ext_iff]) h i
 have hj := transfer d j hi
 have e1 := exchange_ne d j ie
 have e2 := exchange_ne d j de
 have sid : exchange d j i = i := by simp [exchange,id',ij]
 rw [sid,exchange_self] at hj
 rw [sid] at e1
 rw [exchange_self] at e2
 have hk := transfer (exchange d j e) k hj
 rw [exchange_self,show exchange (exchange d j e) k i = i by unfold exchange at *;grind,
   show exchange (exchange d j e) k j = j by unfold exchange at *;grind] at hk
 exact hk
end Sweeps
