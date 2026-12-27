import Join65
namespace Cooling65.Packing

variable {S : Spider} {h : Nat} {b : Book S h} (F : Frame b) {J : Plan}

theorem joinApart65 (p : FreePlan65 F.L.track F.R.track (others65 b) S.len b.e J)
    (d : Bool) {i k : Nat} (m : i∈b.problem.ids) (n : k∈b.problem.ids) (ne : i≠k) :
    Apart (side65 d (join65 F J i)) (side65 d (join65 F J k)) := by
  have ab : Apart (side65 d F.a) (side65 d F.d) := by
    cases d
    · exact F.ok.2.2.1
    exact F.ok.2.2.2
  apply apartDisjoint65
  intro v u w
  have free (a : Nat) (a1 : a∈b.problem.ids) (a2 : a≠b.x) (a3 : a≠secondId b)
      (z : v∈block (side65 d (J a))) :=
    (freeComplement65 F d v).mp ((p.2.2 d v).mpr ⟨a,(otherSide65 a1).mpr ⟨a2,a3⟩,z⟩)
  unfold join65 at u w
  split at u
  · split at w
    · omega
    split at w
    · exact noOverlap ab u w
    exact (free k n (by assumption) (by assumption) w).2.1 u
  next x =>
    split at u
    · split at w
      · exact noOverlap ab w u
      split at w
      · omega
      exact (free k n (by assumption) (by assumption) w).2.2 u
    next y =>
      have q := free i m x y u
      split at w
      · exact q.2.1 w
      next l =>
        split at w
        · exact q.2.2 w
        next r =>
          have z := p.2.1 i ((otherSide65 m).mpr ⟨x,y⟩) k ((otherSide65 n).mpr ⟨l,r⟩) ne
          cases d
          · exact noOverlap z.1 u w
          exact noOverlap z.2 u w

def trim65 (A : Job) : Job := ⟨clearAt 0 A.l,clearAt 0 A.r⟩

theorem trimShift65 (A : Job) : Shift A (trim65 A) := by
  have z (s : Seg) : Earlier s (clearAt 0 s) := by
    unfold Earlier clearAt;split <;> simp_all
  exact ⟨z _,z _⟩

theorem trimBlock65 (A : Job) (d : Bool) :
    block (side65 d (trim65 A))=block (side65 d A) := by
  have z (s : Seg) : block (clearAt 0 s)=block s := by
    unfold clearAt;split <;> simp_all [block]
  cases d <;> exact z _

theorem tile65 {ids : List Nat} {s : Nat → Seg} {n : Nat}
    (nd : ids.Nodup) (bd : ∀ a∈ids, (s a).stop≤n)
    (dis : ∀ i∈ids, ∀ j∈ids, i≠j → Apart (s i) (s j))
    (full : ∀ v, v<n ↔ ∃ i∈ids, v∈block (s i)) : Tiling ids s n := by
  refine ⟨nd,bd,dis,?_⟩
  have unique : (ids.flatMap fun i => block (s i)).Nodup := by
    clear full bd
    induction ids with
    | nil => simp
    | cons a l ih =>
      obtain ⟨na,nl⟩ := List.nodup_cons.mp nd
      rw [List.flatMap_cons,List.nodup_append]
      refine ⟨List.nodup_range',ih nl (fun i hi j hj =>
        dis i (by simp [hi]) j (by simp [hj])),?_⟩
      intro i hi j hj eq
      subst j
      obtain ⟨b,hb,v⟩ := List.mem_flatMap.mp hj
      have ne : a≠b := by intro e;subst b;contradiction
      exact noOverlap (dis a (by simp) b (by simp [hb]) ne) hi v
  have perm := (List.perm_ext_iff_of_nodup unique (List.nodup_range (n:=n))).mpr (by
    intro v;rw [List.mem_flatMap,List.mem_range,full])
  have eq := perm.length_eq
  rw [List.length_range] at eq
  rw [←eq]
  clear full unique perm eq bd dis nd
  induction ids with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons,List.length_append,←ih]
    simp [block,sum]

#print axioms joinApart65
#print axioms tile65
end Cooling65.Packing
