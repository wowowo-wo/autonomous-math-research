import Books
import Grading
namespace Cooling65.Packing

variable {S : Spider} {h : Nat} (b : Book S h) {J : Plan}

def boundaryArm (J : Plan) (a : Nat) :=
  b.x≠a ∧ b.y≠a ∧ 0<(J a).l.w ∧ 0<(J a).r.w

theorem fullCuts (best : Best b.problem J) :
    ∃ C : Cuts b.problem J, C.r ≤ S.arms ∧
      ∀ a, (∃ i, i<C.r ∧ C.b i=a) ↔ a∈b.problem.ids ∧ boundaryArm b J a := by
  let keep := fun a => decide (b.x≠a ∧ b.y≠a ∧ 0<(J a).l.w ∧ 0<(J a).r.w)
  let le := fun a d => decide ((J a).l.x ≤ (J d).l.x)
  let rawIds := b.problem.ids.filter keep
  let L := rawIds.mergeSort le
  have perm : L.Perm rawIds := List.mergeSort_perm _ _
  have memL (a : Nat) : a∈L ↔ a∈b.problem.ids ∧ boundaryArm b J a := by
    rw [perm.mem_iff]
    simp [rawIds,keep,boundaryArm]
  have ndL : L.Nodup := perm.nodup_iff.mpr (b.problem.nd.sublist List.filter_sublist)
  have cmp : L.Pairwise (fun a d => le a d=true) := by
    apply List.pairwise_mergeSort
    · intro i j k; simp [le]; omega
    intro i j; simp [le]; omega
  let f := fun i : Nat => L[i]?.getD 0
  have eq (i : Nat) (hi : i<L.length) : f i=L[i] := by
    simp [f,List.getElem?_eq_getElem hi]
  have valid (i : Nat) (hi : i<L.length) :
      f i∈b.problem.ids ∧ Regular b.problem (f i) ∧ Split (J (f i)) := by
    rw [eq i hi]
    obtain ⟨m,x,y,sp⟩ := (memL _).mp (List.getElem_mem hi)
    exact ⟨m,ordinary b x y,sp⟩
  have chain (i j : Nat) (ij : i<j) (hj : j<L.length) :
      f i≠f j ∧ Before (J (f i)) (J (f j)) := by
    have hi := Nat.lt_trans ij hj
    have ne : f i≠f j := by
      rw [eq i hi,eq j hj]
      exact List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp ndL) i j hi hj ij
    have lt : (J (f i)).l.x ≤ (J (f j)).l.x := by
      rw [eq i hi,eq j hj]
      exact of_decide_eq_true (List.pairwise_iff_getElem.mp cmp i j hi hj ij)
    obtain ⟨mi,ri,si⟩ := valid i hi
    obtain ⟨mj,rj,sj⟩ := valid j hj
    refine ⟨ne,?_⟩
    rcases ordered best mi mj ne ri rj si sj with u|v
    · exact u
    unfold Before Seg.stop at v
    unfold Split at sj
    omega
  refine ⟨⟨L.length,f,valid,chain⟩,?_,?_⟩
  · change L.length ≤ S.arms
    rw [perm.length_eq]
    have bd := List.length_filter_le keep b.problem.ids
    simpa [rawIds,Book.problem] using bd
  intro a
  change (∃ i, i<L.length ∧ f i=a) ↔ _
  rw [←memL,List.mem_iff_getElem]
  constructor
  · rintro ⟨i,u,v⟩;exact ⟨i,u,(eq i u).symm.trans v⟩
  rintro ⟨i,u,v⟩;exact ⟨i,u,(eq i u).trans v⟩

#print axioms fullCuts
end Cooling65.Packing
