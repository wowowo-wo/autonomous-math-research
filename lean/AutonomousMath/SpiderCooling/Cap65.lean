import SplitBlocks
namespace Cooling65.Packing

variable {S : Spider} {h : Nat} {b : Book S h}

def size65 (S : Spider) := 1+sum (List.range' 1 S.arms) S.len
def cap65 (S : Spider) (h : Nat) := size65 S+h+2*S.arms+2

theorem armCap {i : Nat} (m : i∈b.problem.ids) : b.problem.len i ≤ cap65 S h := by
  have t := ((List.perm_cons_erase m).map S.len).sum_nat
  simp only [List.map_cons,List.sum_cons] at t
  change S.len i≤1+(b.problem.ids.map S.len).sum+h+2*S.arms+2
  omega

def GapOK65 (N : Nat) (g : Gap) := g.low≤g.high ∧ g.high≤N

theorem partBound65 (H : Holes) {N lo hi : Nat} (n : H.n≤N) (r : hi≤H.track.n) :
    GapOK65 N (gapPart H.track lo hi) := by
  unfold gapPart GapOK65
  split
  · simp only
    have := H.rankBound (show hi-1<H.track.n by omega)
    have := rankDelta H.track (show lo≤hi-1 by omega) (by omega)
    omega
  simp

theorem threeBound65 (H : Holes) {N lo hi : Nat} (n : H.n≤N) (r : hi≤H.track.n) (i : Nat) :
    GapOK65 N (three H.track lo hi i) := by
  unfold three
  (repeat' split) <;> apply partBound65 H n <;> omega

theorem Frame.cap (F : Frame b) :
    F.L.n≤h ∧ F.R.n≤h ∧ F.L.track.n≤h ∧ F.R.track.n≤h := by
  have l : b.problem.left≤h := b.span
  have r : b.problem.right≤h := Nat.sub_le _ _
  have := F.leftSpec.1
  have := F.leftSpec.2.1
  have := F.rightSpec.1
  have := F.rightSpec.2.1
  omega

theorem Frame.limits (F : Frame b) {p x y : Pos} {k : Nat}
    (u : x.1≤F.L.track.n) (v : x.2≤F.R.track.n) (w : k≤cap65 S h)
    (s : y.1≤h+1) (t : y.2≤h+1) :
    Limits (cap65 S h) ⟨ends F.L.track F.R.track p x,k⟩ y := by
  have bd := F.cap
  have c : h+1≤cap65 S h := by unfold cap65; omega
  have ok (i : Fin 6) : GapOK65 (cap65 S h) (ends F.L.track F.R.track p x i) := by
    unfold ends
    split
    · exact threeBound65 F.L (by omega) u _
    exact threeBound65 F.R (by omega) v _
  exact ⟨⟨w,fun i => ⟨Nat.le_trans (ok i).1 (ok i).2,(ok i).2⟩⟩,by omega,by omega,
    fun i => (ok i).1⟩

theorem Frame.pick (F : Frame b) {p x y : Pos}
    (q : ValidChoice F.L.track F.R.track p x y)
    (w : price b.e ⟨seg F.L.track x.1 y.1,seg F.R.track x.2 y.2⟩ ≤ cap65 S h) :
    (splitJob F.L.track F.R.track b.e p x y,y)∈
      (factory F.L.track F.R.track b.e (cap65 S h)).options p := by
  have := F.cap
  unfold ValidChoice Block at q
  apply choose_split q
  exact F.limits (x:=x) (by omega) (by omega) w (by omega) (by omega)

theorem Frame.finish (F : Frame b) {p : Pos}
    (l : p.1≤F.L.track.n) (r : p.2≤F.R.track.n) :
    (tailJob F.L.track F.R.track p,lastPos F.L.track F.R.track)∈
      (factory F.L.track F.R.track b.e (cap65 S h)).options p := by
  have := F.cap
  apply choose_tail l r
  exact F.limits (x:=(F.L.track.n,F.R.track.n)) (Nat.le_refl _) (Nat.le_refl _)
    (Nat.zero_le _) (by unfold lastPos;simp only;omega) (by unfold lastPos;simp only;omega)

#print axioms Frame.pick
#print axioms Frame.finish
end Cooling65.Packing
