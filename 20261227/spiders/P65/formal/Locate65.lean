import OneChunk65
namespace Cooling65.Packing

variable {S : Spider} {h : Nat} {b : Book S h} {J : Plan}
variable (C : Cuts b.problem J)

theorem groupOfCut65 {i : Nat} (hi : i<C.r) : groupAt C (C.b i) C.r=i := by
  have idx := (cutIndex C (C.b i) C.r (Nat.le_refl _)).2
  have s := (C.atCut i hi).2.2
  have notSelf : ¬behind C (C.b i) i := by
    unfold behind After Seg.stop
    unfold Split at s
    omega
  have m := mt (idx i hi).mp notSelf
  by_cases p : groupAt C (C.b i) C.r<i
  · have t := (C.chain _ i p hi).2
    have sp := (C.atCut _ (Nat.lt_trans p hi)).2.2
    have z : behind C (C.b i) (groupAt C (C.b i) C.r) := by
      unfold behind After
      unfold Before at t
      unfold Split at sp
      omega
    have := (idx _ (Nat.lt_trans p hi)).mpr z
    omega
  omega

theorem singleBefore65 (p : Legal b.problem J) {a i : Nat} (ha : a∈b.problem.ids)
    (single : ¬Split (J a)) (used : 0<(J a).l.w+(J a).r.w) (hi : i<C.r) :
    groupAt C a C.r≤i ↔ Before (J a) (J (C.b i)) := by
  have idx := (cutIndex C a C.r (Nat.le_refl _)).2 i hi
  obtain ⟨m,_,s⟩ := C.atCut i hi
  have ne : a≠C.b i := by intro e;rw [e] at single;contradiction
  have dis := p.apart _ ha _ m ne
  unfold behind After Seg.stop at idx
  unfold Before Seg.stop
  unfold Independent Apart Seg.stop at dis
  unfold Split at s single
  constructor
  · intro;omega
  intro t;omega

#print axioms groupOfCut65
#print axioms singleBefore65
end Cooling65.Packing
