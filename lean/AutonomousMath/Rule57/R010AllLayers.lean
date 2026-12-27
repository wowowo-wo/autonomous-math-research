import R010Strip
namespace Sweeps.Local
variable {k n : Nat}

def anchor (k : Nat) : Fin (k+4) := if h : 4<k then ⟨3,by omega⟩ else center k
theorem atAnchor (m : X (k+4)) (h : m (anchor k)) (h' : m (after (anchor k))) :
    Pack (Index k) (fire m) := by
 unfold anchor at h h'
 by_cases big : 4 < k
 · rw [dite_eq_left big] at h h'
   apply fromBig big m h
   rw [show after (n:=k+4) ⟨3,by omega⟩ = ⟨4,by omega⟩ by
     apply Fin.ext;unfold after nextSite;dsimp;split <;> omega] at h'
   exact h'
 rw [dite_eq_right big] at h h'
 obtain ⟨a,inj,col⟩ := goodWindow (by omega) m h h'
 exact ⟨a,inj,fun i => (col i).1⟩

-- Rotation from a canonical observation window to the observed pair.
def rot (a b i : Fin n) : Fin n :=
 let d := if a.val ≤ b.val then b.val-a.val else n-a.val+b.val
 ⟨if i.val+d < n then i.val+d else i.val+d-n,by
    dsimp [d];split <;> split <;> omega⟩

theorem rot_self (a b : Fin n) : rot a b a = b := by
 apply Fin.ext;unfold rot;dsimp only;split <;> split <;> omega
theorem rot_back (a b i : Fin n) : rot b a (rot a b i) = i := by
 apply Fin.ext;unfold rot;dsimp only;split <;> split <;> split <;> split <;> omega
theorem rot_after (a b i : Fin n) : rot a b (after i) = after (rot a b i) := by
 apply Fin.ext;unfold rot after nextSite;dsimp only;split <;> split <;> split <;> split <;> split <;> omega
theorem after_before (i : Fin n) : after (before i) = i := by
 apply Fin.ext;exact next_prev i.isLt
theorem before_after (i : Fin n) : before (after i) = i := by
 apply Fin.ext;unfold before after prev nextSite;dsimp only;split <;> split <;> omega
theorem rot_before (a b i : Fin n) : rot a b (before i) = before (rot a b i) := by
 have h := congrArg before (rot_after a b (before i))
 rw [after_before,before_after] at h; exact h.symm

def shift (a b : Fin n) (s : X n) : X n := fun j => s (rot a b j)
theorem shift_inv (a b : Fin n) (s : X n) : shift b a (shift a b s) = s := by
 funext i;unfold shift;rw [rot_back]
theorem shift_rule (a b : Fin n) (m s : X n) :
    shift a b (fire m s) = fire (shift a b m) (shift a b s) := by
 funext j;simp [shift,fire,rot_before,rot_after]

theorem layerPack (m : X (k+4)) (i : Fin (k+4)) (hi : m i) (hj : m (after i)) :
    Pack (Index k) (fire m) := by
 let a := anchor k
 have h : shift a i m a := by unfold shift;rw [rot_self];exact hi
 have h' : shift a i m (after a) := by unfold shift;rw [rot_after,rot_self];exact hj
 obtain ⟨t,inj,col⟩ := atAnchor _ h h'
 refine ⟨fun u b => shift i a (t u b),?_,?_⟩
 · intro u b v c eq
   apply inj
   have he := congrArg (shift a i) eq
   simpa only [shift_inv] using he
 intro u
 have z := congrArg (shift i a) (col u)
 rw [shift_rule,shift_inv,shift_rule,shift_inv] at z
 exact z

theorem locate (k : Nat) (h : 4 ≤ k+4) (l : List Nat)
    (sub : ∀ i ∈ l, i < k+4) (touch : ¬Apart (ring (k+4) h) l) :
    ∃ i : Fin (k+4), i.val ∈ l ∧ (after i).val ∈ l := by
 apply Classical.byContradiction
 intro no;apply touch
 intro z hz
 let i : Fin (k+4) := ⟨z,sub z hz⟩
 constructor
 · intro he
   apply no;refine ⟨before i,he,?_⟩
   rw [after_before];exact hz
 · intro he;exact no ⟨i,hz,he⟩

theorem tied (k : Nat) (h : 4 ≤ k+4) : TiedLayer k h := by
 intro l _ sub touch
 let m : X (k+4) := fun z => decide (z.val ∈ l)
 obtain ⟨i,hi,hj⟩ := locate k h l sub touch
 refine ⟨_,layerPack m i (decide_eq_true hi) (decide_eq_true hj),?_⟩
 intro s;funext j
 simp [layer,ring,fire,m,trim,before,after]

end Sweeps.Local
namespace Sweeps
theorem classification (k : Nat) (h : 4 ≤ k+4) (f : X (k+4) → X (k+4)) :
    Achieves h f ↔ EvenPerm f ∨ Pack (Index k) f :=
 reduction k h (Local.tied k h) f
#print axioms classification
end Sweeps
