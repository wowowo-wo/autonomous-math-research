import Untrace65
namespace Cooling65.Packing

variable (T : Track)

def chunkLo65 (a t : Nat) := if t=0 then a else if t=1 then max a T.cut1 else max a T.cut2
def chunkHi65 (z t : Nat) := if t=0 then min z T.cut1 else if t=1 then min z T.cut2 else z

theorem chunks65 (a z t : Nat) :
    three T a z t=gapPart T (chunkLo65 T a t) (chunkHi65 T z t) := by
  unfold three chunkLo65 chunkHi65
  (repeat' split) <;> first | rfl | omega

theorem noJump65 {i j : Nat} (lo : i<j) (hi : j≤T.n)
    (first : j≤T.cut1 ∨ T.cut1≤i) (second : j≤T.cut2 ∨ T.cut2≤i) :
    Block T i j := by
  have unit (d : Nat) (u : i+d<j) : T.rank (i+d)=T.rank i+d := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [←Nat.add_assoc,T.unit (i+d) (by omega) (by omega) (by omega),ih (by omega)]; omega
  have := unit (j-1-i) (by omega)
  rw [show i+(j-1-i)=j-1 by omega] at this
  exact ⟨lo,hi,by omega⟩

theorem chunkBlock65 {a z t : Nat} (u : z≤T.n)
    (p : chunkLo65 T a t < chunkHi65 T z t) :
    Block T (chunkLo65 T a t) (chunkHi65 T z t) := by
  have := T.ordered
  apply noJump65 T p <;> unfold chunkHi65 chunkLo65 at * <;> (repeat' split at *) <;> omega

theorem partRank65 {a z v : Nat} (p : Block T a z) :
    ((gapPart T a z).low<v ∧ v≤(gapPart T a z).high) ↔
      ∃ i, a≤i ∧ i<z ∧ T.rank i=v := by
  have lo := p.1
  have := T.positive a (Nat.lt_of_lt_of_le lo p.2.1)
  have eq := p.2.2
  simp only [gapPart,ite_eq_left lo]
  constructor
  · intro b
    refine ⟨a+(v-T.rank a),by omega,by omega,?_⟩
    rw [continuousRanks T p _ (by omega) (by omega)];omega
  rintro ⟨i,x,y,rfl⟩
  rw [continuousRanks T p i x y]
  omega

theorem chunkRank65 {a z t v : Nat} (u : z≤T.n) :
    ((three T a z t).low<v ∧ v≤(three T a z t).high) ↔
      ∃ i, chunkLo65 T a t≤i ∧ i<chunkHi65 T z t ∧ T.rank i=v := by
  rw [chunks65]
  by_cases p : chunkLo65 T a t < chunkHi65 T z t
  · exact partRank65 T (chunkBlock65 T u p)
  rw [gapPart,ite_eq_right p]
  simp only
  constructor
  · intro;omega
  rintro ⟨_,_,_,_⟩;omega

#print axioms chunkRank65
end Cooling65.Packing
