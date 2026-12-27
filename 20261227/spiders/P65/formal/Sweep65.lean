import Untrace65
namespace Cooling65.Packing

variable {S : Spider} {h : Nat} (b : Book S h)

def others65 := b.problem.ids.filter fun i => decide (b.x≠i ∧ b.y≠i)
def lengths65 := sorted ((others65 b).map S.len)

theorem otherMem65 (i : Nat) : i∈others65 b ↔ i∈b.problem.ids ∧ b.x≠i ∧ b.y≠i := by
  simp [others65]

theorem lengthsBound65 : (lengths65 b).length≤S.arms := by
  unfold lengths65
  rw [(sortedPerm _).length_eq,List.length_map]
  have v := List.length_filter_le (fun i => decide (b.x≠i ∧ b.y≠i)) b.problem.ids
  simpa [others65,Book.problem] using v

theorem fuelBound65 {r : Nat} (u : r≤S.arms) :
    r+1+(lengths65 b).length+1≤cap65 S h := by
  have := lengthsBound65 b
  unfold cap65
  omega

variable {b}

def checkFrame65 (F : Frame b) (r : Nat) :=
  solve F.L.track F.R.track b.e (r+1) (cap65 S h) (lengths65 b)

def sweep65 (S : Spider) (h : Nat) := (books S h).any fun b =>
  (frames b).any fun F => (List.range (S.arms+1)).any (checkFrame65 F)

def Routed65 (F : Frame b) (r : Nat) :=
  ∃ U : Route65 F.L.track F.R.track r,
    (∀ i, i<r → (U.item b.e i).need≤cap65 S h) ∧
    ∃ ys, ys.map Ticket.length=lengths65 b ∧ assignedOrder (r+1) 0 ys ∧
      Fits b.e (r+1) (U.item b.e) ys

theorem checkFrame_iff65 (F : Frame b) {r : Nat} (u : r≤S.arms) :
    checkFrame65 F r=true ↔ Routed65 F r := by
  unfold checkFrame65
  rw [solve_iff _ _ _ _ _ _ (fuelBound65 b u)]
  constructor
  · rintro ⟨G,t,ys,m,o,f⟩
    obtain ⟨U,p⟩ := routeOfTrace65 t
    refine ⟨U,?_,ys,m,o,?_⟩
    · intro i hi
      rw [←p i (by omega)]
      have small {L R : Track} {e N k : Nat} {q : Pos}
          (tr : Trace (factory L R e N) G (r+1) k q) (ki : k≤i) : (G i).need≤N := by
        generalize eq : r+1 = a at tr
        induction tr with
        | finish _ => omega
        | @load _ _ j _ mem _ ih =>
          by_cases z : i=j
          · subst i;exact (optionBounds mem).1.1.1
          exact ih (by omega)
      exact small t (Nat.zero_le _)
    intro i hi
    rw [←p i (by omega)]
    exact f i hi
  rintro ⟨U,w,a⟩
  exact ⟨_,makeTrace65 F U w,a⟩

theorem sweep_iff65 : sweep65 S h=true ↔
    ∃ b : Book S h, ∃ F : Frame b, ∃ r, r≤S.arms ∧ Routed65 F r := by
  simp only [sweep65,List.any_eq_true,List.mem_range,Nat.lt_succ_iff]
  constructor
  · rintro ⟨b,_,F,_,r,t,v⟩
    exact ⟨b,F,r,t,(checkFrame_iff65 F t).mp v⟩
  rintro ⟨b,F,r,t,v⟩
  exact ⟨b,allBooks b,F,allFrames b F,r,t,(checkFrame_iff65 F t).mpr v⟩

#print axioms sweep_iff65
end Cooling65.Packing
