import Frame65
namespace Cooling65.Packing

def segList65 (n : Nat) : List Seg :=
  let L := List.range (n+1)
  (pairs65 L L).map (fun z => ⟨z.1,z.2⟩)

theorem memSeg65 {n : Nat} {s : Seg} (u : s.stop≤n) : s∈segList65 n := by
  unfold Seg.stop at u
  exact List.mem_map.mpr ⟨(s.x,s.w),memPairs65.mpr
    ⟨List.mem_range.mpr (by omega),List.mem_range.mpr (by omega)⟩,rfl⟩

variable {S : Spider} {h : Nat} (b : Book S h)

def jobList65 : List Job :=
  (pairs65 (segList65 b.problem.left) (segList65 b.problem.right)).map (fun z => ⟨z.1,z.2⟩)

theorem memJob65 {A : Job} (u : Limit b.problem A) : A∈jobList65 b :=
  List.mem_map.mpr ⟨(A.l,A.r),memPairs65.mpr ⟨memSeg65 u.1,memSeg65 u.2⟩,rfl⟩

def frames : List (Frame b) :=
  (pairs65 (jobList65 b) (jobList65 b)).filterMap fun z =>
    if p : Allowed b z.1 z.2 then some ⟨z.1,z.2,p⟩ else none

theorem allFrames (F : Frame b) : F∈frames b := by
  refine List.mem_filterMap.mpr ⟨(F.a,F.d),memPairs65.mpr
    ⟨memJob65 b F.ok.1.1,memJob65 b F.ok.2.1.1⟩,?_⟩
  simp only [dite_eq_left F.ok]

theorem frameCount : (frames b).length ≤ (h+1)^8 := by
  have job : (jobList65 b).length ≤ (h+1)^4 := by
    have l : b.problem.left≤h := b.span
    have r : b.problem.right≤h := Nat.sub_le _ _
    have one {m : Nat} (u : m≤h) : (segList65 m).length ≤ (h+1)^2 := by
      simp only [segList65,List.length_map,lengthPairs65,List.length_range,Nat.pow_two]
      exact Nat.mul_le_mul (by omega) (by omega)
    simp only [jobList65,List.length_map,lengthPairs65]
    rw [show 4=2+2 from rfl,Nat.pow_add]
    exact Nat.mul_le_mul (one l) (one r)
  unfold frames
  apply Nat.le_trans (List.length_filterMap_le _ _)
  rw [lengthPairs65,show 8=4+4 from rfl,Nat.pow_add]
  exact Nat.mul_le_mul job job

#print axioms allFrames
#print axioms frameCount
end Cooling65.Packing
