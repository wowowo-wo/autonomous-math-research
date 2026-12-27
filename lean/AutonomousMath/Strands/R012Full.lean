import R012Colour
namespace Strand
open Cell
variable {p n r : Nat} {m : Int} (T : Tracks n p m)
def edgeMotion (e : Edge r p) (dir : Bool) (t : Nat) :=
 if dir then move (e.row t 0) else -move (e.row t 0)

theorem Tracks.headMotion (hr : r < 512) (run : Runs false r T.row) :
   edgeMotion (T.head hr run) false = T.d 0 := by
 funext t
 have h := (occ_valid _ _ (T.atSlot 0 (Nat.zero_le n) t)).2.2.2
 have mf : ∀ a, -move (flip a) = move a := by intro a; cases a <;> decide
 simp [edgeMotion,head,mf,h,d]
theorem Tracks.tailMotion (run : Runs false r T.row) :
    edgeMotion (T.tail run) true = T.d n := by
 funext t
 have h := (occ_valid _ _ (T.atSlot n (Nat.le_refl n) t)).2.2.2
 simp [edgeMotion,tail,h,d]

def view (e : Edge r p) (hp : 0 < p) (k : Nat) :
    Trace e (0+k) (boundary r k) := ((start e).pruned hp).iterate hp k
theorem gains (e : Edge r p) (hp : 0 < p) (k : Nat) (dir : Bool) :
    (fun t => gain dir ((view e hp k).v t)) = edgeMotion e dir := by
 funext t; unfold gain edgeMotion; rw [(view e hp k).last t]

theorem reject (e : Edge r p) (hp : 0 < p) {dir : Bool} {k : Nat}
    (ok : screen r k dir) (hd : 0 < total (edgeMotion e dir) 0 p)
    (slow : total (edgeMotion e dir) 0 p < (p : Int)) : False := by
 rw [←gains e hp k] at hd slow
 have locked := (view e hp k).positive dir (lock dir) ok hd
 have speed : ∀ t, gain dir ((view e hp k).v t) = 1 := by
   intro t
   have h := of_decide_eq_true (locked t)
   unfold gain; rw [h]; cases dir <;> decide
 have all : ∀ j, total (fun t => gain dir ((view e hp k).v t)) 0 j = (j : Int) := by
   intro j; induction j with
   | zero => simp [total]
   | succ j ih => rw [total,ih,speed];omega
 have := all p; omega

theorem reject78 (e : Edge 78 p) (hp : 0 < p) (hd : 0 < total (edgeMotion e false) 0 p) : False := by
 rw [←gains e hp 7] at hd
 let t := view e hp 7
 have h := t.positive false repeatable beltChecked hd
 let b : Trace e (0+7) belt :=
    { v := fun z => (t.v z).cut
      cycle := fun z => congrArg V.cut (t.cycle z)
      first := t.first
      last := t.last
      edge := by
        intro z
        obtain ⟨a,ha,he⟩ := List.any_eq_true.mp (h z)
        exact of_decide_eq_true he ▸ ha }
 exact endless b hp

theorem Tracks.full (hp : 0 < p) (hd : 0 < drift p m) (slow : drift p m < (p : Int))
   (hr : r < 512) (ee : r.testBit 4 = false) (se : r.testBit 1 = true)
   (run : Runs false r T.row) : False := by
 have h := List.all_eq_true.mp classified r (List.mem_range.mpr hr)
 have ht : total (edgeMotion (T.tail run) true) 0 p = drift p m := by
   rw [T.tailMotion run,T.distance (Nat.le_refl n)]
 have hf : total (edgeMotion (T.head hr run) false) 0 p = drift p m := by
   rw [T.headMotion hr run,T.distance (Nat.zero_le n)]
 simp only [acceptable,Bool.or_eq_true,beq_iff_eq,se,ee,Bool.not_true,
   Bool.false_eq_true,or_false,List.any_eq_true,atWidth] at h
 rcases h with (h|h)|⟨k,_,ok|ok⟩
 · subst r; exact T.no14 run hp hd
 · subst r
   have bad : ∀ r, r=78 → ∀ e : Edge r p, 0 < total (edgeMotion e false) 0 p → False := by
     intro r he e; subst r; exact reject78 e hp
   exact bad _ (by native_decide : mirror 78 = 78) (T.head hr run) (by omega)
 · exact reject (T.tail run) hp ok (by omega) (by omega)
 · exact reject (T.head hr run) hp ok (by omega) (by omega)
#print axioms Tracks.full
end Strand
