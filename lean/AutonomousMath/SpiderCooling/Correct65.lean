import Tile65
namespace Cooling65.Packing
open Cooling63

variable {S : Spider} {h : Nat} {b : Book S h} (F : Frame b) {J : Plan}

theorem joinedTiles65 (p : FreePlan65 F.L.track F.R.track (others65 b) S.len b.e J)
    (d : Bool) : Tiling b.problem.ids (fun i => side65 d (trim65 (join65 F J i))) (span65 b d) := by
  apply tile65 b.problem.nd
  · intro i m
    let A := join65 F J i
    have v : side65 d (trim65 A)=clearAt 0 (side65 d A) := by cases d <;> rfl
    change (side65 d (trim65 A)).stop≤_
    rw [v,clearAt]
    split
    · simp [Seg.stop]
    next t =>
      have z := (joinCover65 F p d ((side65 d A).stop-1)).mpr
        ⟨i,m,show (side65 d A).stop-1∈block (side65 d A) by
          rw [blockMem];unfold Seg.stop;omega⟩
      omega
  · intro i m k n ne
    apply apartDisjoint65
    intro v a c
    rw [trimBlock65] at a c
    exact noOverlap (joinApart65 F p d m n ne) a c
  intro v
  simp only [trimBlock65]
  exact joinCover65 F p d v

theorem joinedLegal65 (p : FreePlan65 F.L.track F.R.track (others65 b) S.len b.e J) :
    Legal b.problem (fun i => trim65 (join65 F J i)) := by
  have l := joinedTiles65 F p false
  have r := joinedTiles65 F p true
  exact ⟨fun i m => Nat.le_trans (b.problem.monotone i _ _ (trimShift65 _)) (joinFit65 F p m),
    fun i m => ⟨l.bound i m,r.bound i m⟩,
    fun i m k n ne => ⟨l.dis i m k n ne,r.dis i m k n ne⟩,l.total,r.total⟩

theorem routedLegal65 {r : Nat} (q : Routed65 F r) : ∃ J, Legal b.problem J := by
  obtain ⟨U,_,ys,input,_,fit⟩ := q
  obtain ⟨ids,perm,lens⟩ := sortedIds65 b
  have nd : ids.Nodup := perm.nodup_iff.mpr (b.problem.nd.sublist List.filter_sublist)
  obtain ⟨z,rfl,eq⟩ := linkIds65 nd (input.trans lens.symm)
  obtain ⟨J,ok⟩ := mergeLocal65 U nd eq fit
  have p : FreePlan65 F.L.track F.R.track (others65 b) S.len b.e J := by
    unfold FreePlan65 at ok
    simp only [perm.mem_iff] at ok
    exact ok
  exact ⟨_,joinedLegal65 F p⟩

theorem sweepSound65 (big : 1≤h) (yes : sweep65 S h=true) : run S (h+2)=true := by
  obtain ⟨b,F,_,_,t⟩ := sweep_iff65.mp yes
  obtain ⟨J,w⟩ := routedLegal65 F t
  exact (optimal_iff big).mpr ⟨b,optimal w⟩

theorem sweepCorrect65 (big : 1≤h) :
    sweep65 S h=true ↔ ∃ f, Plays (Near S) (h+2) f := by
  rw [←run_iff]
  exact ⟨sweepSound65 big,sweepComplete65 big⟩

#print axioms joinedLegal65
#print axioms routedLegal65
#print axioms sweepCorrect65
end Cooling65.Packing
