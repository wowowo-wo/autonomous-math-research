import Local65
namespace Cooling65.Packing

variable {L R : Track} {r : Nat} (U : Route65 L R r)
variable {e : Nat} {len : Nat → Nat} {ids : List Nat} {z : Nat → Ticket}
def fiber65 (ids : List Nat) (z : Nat → Ticket) (j : Nat) (a : Fin 7) :=
  ids.filter (fun i => which65 (z i) j a.val)

theorem fiberMem65 {i j : Nat} {a : Fin 7} : i∈fiber65 ids z j a ↔
    i∈ids ∧ (z i).group=j ∧ (z i).task=a := by
  simp [fiber65,which65,Fin.ext_iff]

theorem fiberSelect65 (eq : ∀ i∈ids, (z i).length=len i) (j : Nat) (a : Fin 7) :
    select (ids.map z) j a.val=(fiber65 ids z j a).map len := by
  rw [select,List.filter_map,List.map_map]
  apply List.map_congr_left
  intro i m
  exact eq i (List.mem_filter.mp m).1

theorem allLocal65 (nd : ids.Nodup) (eq : ∀ i∈ids, (z i).length=len i)
    (fit : Fits e (r+1) (U.item e) (ids.map z)) (j : Nat) (a : Fin 7) :
    ∃ J, Local65 U e len (fiber65 ids z j a) j a J := by
  by_cases t : j≤r
  · have p := fit j (by omega)
    by_cases six : a=6
    · subst a
      apply splitLocal65 U
      rw [←fiberSelect65 eq]
      exact p.1
    let i : Fin 6 := ⟨a.val,by omega⟩
    obtain ⟨x,q,w⟩ := gapSurj65 i
    have eqA : a=pick65 x q := by unfold pick65;rw [w];rfl
    subst a
    apply gapLocal65 U (ids:=fiber65 ids z j (pick65 x q)) t x q (nd.sublist List.filter_sublist)
    rw [←fiberSelect65 eq]
    exact p.2 (gapId65 x q)
  apply emptyLocal65 U
  rintro d v ⟨_,_,_,s⟩
  exact t (slotSpan65 U d s).1

theorem apartDisjoint65 {s t : Seg} (p : ∀ v, v∈block s → v∈block t → False) : Apart s t := by
  by_cases u : Apart s t
  · exact u
  unfold Apart Seg.stop at u
  exact False.elim (p (max s.x t.x) (by rw [blockMem];unfold Seg.stop;omega)
    (by rw [blockMem];unfold Seg.stop;omega))

def FreePlan65 (L R : Track) (ids : List Nat) (len : Nat → Nat) (e : Nat) (J : Plan) :=
  (∀ i∈ids, price e (J i)≤len i) ∧
  (∀ i∈ids, ∀ k∈ids, i≠k → Independent (J i) (J k)) ∧
  ∀ d v, (∃ k, k<(lane65 d L R).n ∧ (lane65 d L R).rank k=v+1) ↔
    ∃ i∈ids, v∈block (side65 d (J i))

theorem mergeLocal65 (nd : ids.Nodup) (eq : ∀ i∈ids, (z i).length=len i)
    (fit : Fits e (r+1) (U.item e) (ids.map z)) : ∃ J, FreePlan65 L R ids len e J := by
  classical
  let fam := fun j a => Classical.choose (allLocal65 U nd eq fit j a)
  have good (j a) : Local65 U e len (fiber65 ids z j a) j a (fam j a) :=
    Classical.choose_spec (allLocal65 U nd eq fit j a)
  let J := fun i => fam (z i).group (z i).task i
  have own (i : Nat) (m : i∈ids) : i∈fiber65 ids z (z i).group (z i).task :=
    fiberMem65.mpr ⟨m,rfl,rfl⟩
  have reg (d : Bool) (v i : Nat) (m : i∈ids) (w : v∈block (side65 d (J i))) :
      region65 U d (z i).group (z i).task v :=
    ((good _ _).2.2 d v).mpr ⟨i,own i m,w⟩
  refine ⟨J,fun i m => (good _ _).1 i (own i m),?_,?_⟩
  · intro i m k n ne
    have ap (d : Bool) : Apart (side65 d (J i)) (side65 d (J k)) := by
      apply apartDisjoint65
      intro v x y
      obtain ⟨g,t⟩ := regionUnique65 U d (reg d v i m x) (reg d v k n y)
      have mi : i∈fiber65 ids z (z k).group (z k).task := fiberMem65.mpr ⟨m,g,t⟩
      have u := (good _ _).2.1 i mi k (own k n) ne
      unfold J at x y
      rw [g,t] at x
      cases d
      · exact noOverlap u.1 x y
      exact noOverlap u.2 x y
    exact ⟨ap false,ap true⟩
  intro d v
  constructor
  · rintro ⟨k,h,w⟩
    obtain ⟨j,a,_,s⟩ := slotFull65 U d h
    obtain ⟨i,m,q⟩ := ((good j a).2.2 d v).mp ⟨k,h,w,s⟩
    obtain ⟨p,g,t⟩ := fiberMem65.mp m
    exact ⟨i,p,by unfold J;rw [g,t];exact q⟩
  rintro ⟨i,m,w⟩
  obtain ⟨k,h,q,_⟩ := reg d v i m w
  exact ⟨k,h,q⟩

#print axioms mergeLocal65
end Cooling65.Packing
