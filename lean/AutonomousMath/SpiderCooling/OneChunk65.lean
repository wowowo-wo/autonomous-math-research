import Chunks65
namespace Cooling65.Packing

def Clean65 (H : Holes) := (H.a.w=0 → H.a.x=H.n) ∧ (H.b.w=0 → H.b.x=H.n)

theorem carveClean65 (n : Nat) (a b : Seg) (ha : a.stop≤n) (hb : b.stop≤n) (u : Apart a b) :
    Clean65 (carve n a b ha hb u) := by
  have p (s : Seg) : (clearAt n s).w=0 → (clearAt n s).x=n := by
    unfold clearAt;split <;> simp_all
  unfold carve
  split
  · exact ⟨p a,p b⟩
  exact ⟨p b,p a⟩

theorem Frame.clean65 {S : Spider} {h : Nat} {b : Book S h} (F : Frame b) :
    Clean65 F.L ∧ Clean65 F.R :=
  ⟨carveClean65 _ _ _ _ _ _,carveClean65 _ _ _ _ _ _⟩

theorem oneChunk65 {H : Holes} (clean : Clean65 H) {i j a z : Nat}
    (p : Block H.track i j) (lo : a≤i) (hi : j≤z) :
    ∃ t : Fin 3, chunkLo65 H.track a t.val≤i ∧ j≤chunkHi65 H.track z t.val := by
  have u := H.order
  have v := H.limit
  unfold Seg.stop at u v
  unfold Clean65 at clean
  unfold Block Holes.track at p
  simp only [Holes.index] at p
  have noCross : (j≤H.a.x ∨ H.a.x≤i) ∧ (j≤H.b.x-H.a.w ∨ H.b.x-H.a.w≤i) := by
    (repeat' split at p) <;> omega
  by_cases l : j≤H.a.x
  · exact ⟨0,lo,by simp [chunkHi65,Holes.track];omega⟩
  by_cases r : j≤H.b.x-H.a.w
  · exact ⟨1,by simp [chunkLo65,Holes.track];omega,by simp [chunkHi65,Holes.track];omega⟩
  exact ⟨2,by simp [chunkLo65,Holes.track];omega,hi⟩

theorem uniqueChunk65 (T : Track) (a z i : Nat) (l : a≤i) (r : i<z) :
    ∃ t : Fin 3, ∀ s : Fin 3,
      (chunkLo65 T a s.val≤i ∧ i<chunkHi65 T z s.val) ↔ s=t := by
  have := T.ordered
  let t : Fin 3 := if i<T.cut1 then 0 else if i<T.cut2 then 1 else 2
  refine ⟨t,?_⟩
  intro s
  rw [Fin.ext_iff]
  unfold t chunkLo65 chunkHi65
  (repeat' split) <;> omega

#print axioms oneChunk65
#print axioms uniqueChunk65
end Cooling65.Packing
