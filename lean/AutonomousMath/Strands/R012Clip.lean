import R012Full
namespace Strand
open Cell
variable {p n r : Nat} {m : Int} (T : Tracks n p m)

theorem Tracks.clipLock (run : Runs true r T.row) (et : r.testBit 5 = true) (t : Nat)
    (h : T.d 0 t = 1) : T.d 0 (t+1) = 1 := by
 have ha : T.a 0 t = L := by
   unfold d at h; cases e : T.a 0 t <;> rw [e] at h <;> first | contradiction | rfl
 have hv : T.row t (T.j 0 t) = L := ((occ_valid _ _ (T.atSlot 0 (Nat.zero_le n) t)).2.2.2.trans
    (congrArg move ha)) |> fun eq => by
      cases e : T.row t (T.j 0 t) <;> rw [e] at eq <;> first | contradiction | rfl
 have hj : T.j 0 (t+1) = T.j 0 t - 1 := by rw [(T.follow 0 (Nat.zero_le n) t).1,ha]; rfl
 have f := run t (T.j 0 (t+1))
 rw [T.outside t (T.j 0 (t+1)) (.inl (by omega)),show T.j 0 (t+1) + 1 = T.j 0 t by omega,hv] at f
 have ev : update true r E L = some L := by
   change make false true (r.testBit 5) = _; rw [et]; rfl
 rw [ev] at f
 unfold d
 rw [←(occ_valid _ _ (T.atSlot 0 (Nat.zero_le n) (t+1))).2.2.2,←Option.some.inj f]; rfl

theorem Tracks.clipRest (run : Runs true r T.row) (et : r.testBit 5 = false)
    (t : Nat) (h : T.d n t = 1) : T.a n (t+1) = B := by
 have ha : T.a n t = L := by
   unfold d at h; cases e : T.a n t <;> rw [e] at h <;> first | contradiction | rfl
 have hv : T.row t (T.j n t) = L := by
   rcases T.back t with he|⟨_,he⟩
   · exact he.trans ha
   · rw [ha] at he;contradiction
 obtain ⟨hj,he⟩ := T.follow n (Nat.le_refl n) t
 rw [ha,show out L = 1 by rfl] at hj he
 have f := run t (T.j n (t+1))
 rw [show T.j n (t+1)+1=T.j n t by omega,hv] at f
 have hslot := T.atSlot n (Nat.le_refl n) (t+1)
 have gen : ∀ x z b, update true r x L = some z → holds z b → entry b = 1 → b = B := by
   intro x z b
   have pred : update true r x L = some B ∨ update true r x L = none ∨
       update true r x L = some C := by
     unfold update; simp [input,left,turn,kind]
     cases x <;> simp [right,make,et] <;> split <;> simp_all
   intro hs
   rw [hs] at pred
   simp at pred
   rcases pred with eq|eq <;> subst z <;> cases b <;> decide
 exact gen _ _ _ f hslot he

theorem Tracks.clipOut (run : Runs true r T.row) (se : r.testBit 1 = true)
    (t : Nat) (h : T.a n t = B) : T.d n (t+1) = -1 := by
 have hj : T.j n (t+1) = T.j n t := by
   rw [(T.follow n (Nat.le_refl n) t).1,h];simp [out]
 have f := run t (T.j n t)
 rw [T.outside t (T.j n t + 1) (.inr (by omega))] at f
 have e : update true r (T.row t (T.j n t)) E = some R := by
   rcases T.back t with eq|⟨eq,_⟩
   · rw [eq,h]
     change make true false (r.testBit 1) = _;rw [se];rfl
   · rw [eq]
     change make true false (r.testBit 1) = _;rw [se];rfl
 rw [e] at f
 unfold d
 rw [←(occ_valid _ _ (T.atSlot n (Nat.le_refl n) (t+1))).2.2.2,hj,←Option.some.inj f];rfl

theorem Tracks.clip (hd : 0 < drift p m) (slow : drift p m < (p : Int))
    (se : r.testBit 1 = true) (run : Runs true r T.row) : False := by
 have hu : ∀ i t, T.d i t ≤ 1 := by
   intro i t;unfold d;cases T.a i t <;> decide
 cases et : r.testBit 5 with
 | true =>
   have ex : ∃ t, T.d 0 t = 1 := by
     apply Classical.byContradiction
     intro hn
     have h0 : ∀ t, T.d 0 t ≤ 0 := by
       intro t
       have hne : T.d 0 t ≠ 1 := fun h => hn ⟨t,h⟩
       have := hu 0 t
       omega
     have := nonpos _ h0 0 p
     rw [T.distance (Nat.zero_le n)] at this;omega
   obtain ⟨t,ht⟩ := ex
   have hf : ∀ j, T.d 0 (t+j) = 1 := by
     intro j; induction j with
     | zero => exact ht
     | succ j ih => exact T.clipLock run et _ ih
   have hall : ∀ j, total (T.d 0) t j = (j : Int) := by
     intro j; induction j with
     | zero => simp [total]
     | succ j ih => rw [total,ih,hf];omega
   have := hall p;rw [T.distance (Nat.zero_le n)] at this;omega
 | false =>
   have hc := cancel (T.d n) (hu n) (fun t ht => T.clipOut run se _ (T.clipRest run et t ht)) p
   have per : Per p (T.d n) := by
     intro t; exact congrArg move (T.cycle n (Nat.le_refl n) t).2
   have h0 : T.d n p = T.d n 0 := by simpa using per 0
   have h1 : T.d n (p+1) = T.d n 1 := by simpa [Nat.add_comm] using per 1
   rw [T.distance (Nat.le_refl n)] at hc
   unfold pending at hc
   simp [h0,h1] at hc;omega
end Strand
