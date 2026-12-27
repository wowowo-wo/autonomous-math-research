import Fill
namespace Cooling65.Packing
open Cooling63

variable {S : Spider} {h : Nat}

def restore (b : Book S h) (l r : Nat → Nat) (i : Nat) :=
  if i=h then b.x else if i=h+1 then b.y else
  if i<b.c+1-b.e then l (b.c+1-b.e-1-i)
  else if b.c<i then r (i-(b.c+1)) else 0

theorem Fills.transport {ids : List Nat} {s : Nat → Seg} {n : Nat} {f g : Nat → Nat}
    (p : Fills ids s n f) (eq : ∀ i, i<n → g i=f i) : Fills ids s n g := by
  refine ⟨fun i hi => (eq i hi).symm ▸ p.1 i hi,?_⟩
  intro a ha i
  by_cases hi : i<n
  · rw [eq i hi]; exact p.2 a ha i
  simpa [hi] using p.2 a ha i

theorem bookAllocation (b : Book S h) {J : Plan} (p : Legal b.problem J) :
    ∃ g, Allocation S (h+2) (axis b.c b.e) g := by
  have tl : Tiling b.problem.ids (fun a => (J a).l) (b.c+1-b.e) :=
    ⟨b.problem.nd,fun i u => (p.bound i u).1,fun i u j v ne => (p.apart i u j v ne).1,p.left⟩
  have tr : Tiling b.problem.ids (fun a => (J a).r) (h-(b.c+1)) :=
    ⟨b.problem.nd,fun i u => (p.bound i u).2,fun i u j v ne => (p.apart i u j v ne).2,p.right⟩
  obtain ⟨l,L⟩ := reconstructColumn tl
  obtain ⟨r,R⟩ := reconstructColumn tr
  let g := restore b l r
  have span := b.span
  have bit := b.bit
  have cut := b.cut
  have hx : g h=b.x := by simp [g,restore]
  have hy : g (h+1)=b.y := by simp [g,restore]
  have before (i : Nat) (hi : i<h) :
      (0<g i ∧ g i≤S.arms) ∨ (g i=0 ∧ i=b.c ∧ b.e=1) := by
    unfold g restore
    rw [ite_eq_right (show i≠h by omega),ite_eq_right (show i≠h+1 by omega)]
    split
    · exact Or.inl ((bookId b _).mp (L.1 _ (by omega)))
    split
    · exact Or.inl ((bookId b _).mp (R.1 _ (by omega)))
    exact Or.inr ⟨rfl,by omega,by omega⟩
  have zero (i : Nat) (hi : i<h+2) (z : g i=0) :
      b.e=1 ∧ min i h=b.c ∧ (i=h → b.x=0) ∧ (i=h+1 → b.y=0) := by
    by_cases t : i<h
    · have := before i t; omega
    have sp := b.special (by
      rcases (show i=h ∨ i=h+1 by omega) with rfl|rfl
      · exact Or.inl (hx.symm.trans z)
      · exact Or.inr (hy.symm.trans z))
    exact ⟨sp.2,by omega,fun e => hx.symm.trans (e ▸ z),fun e => hy.symm.trans (e ▸ z)⟩
  have ts : TimeSplit h b.c b.e g := by
    refine ⟨bit,cut,span,?_⟩
    intro e t
    simp [g,restore,e,show b.c≠h by omega,show b.c≠h+1 by omega]
  refine ⟨g,by unfold axis; omega,?_,?_,?_,?_⟩
  · intro i hi
    rcases (show i<h ∨ i=h ∨ i=h+1 by omega) with t|rfl|rfl
    · have := before i t; omega
    · rw [hx];exact b.bx
    · rw [hy];exact b.by'
  · intro i hi z
    have := zero i hi z
    unfold axis stamp
    omega
  · intro i hi j hj zi zj
    have u := zero i hi zi
    have v := zero j hj zj
    have d := b.distinct
    omega
  intro a pos bd
  rw [exactCharge ts pos,hx,hy]
  have ha := (bookId b a).mpr ⟨pos,bd⟩
  have ll : Fills b.problem.ids (fun k => (J k).l) (b.c+1-b.e) (leftCol b.c b.e g).g := by
    apply L.transport
    intro i hi
    change restore b l r (b.c+1-b.e-1-i) = l i
    unfold restore
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
    congr 1
    omega
  have rr : Fills b.problem.ids (fun k => (J k).r) (h-(b.c+1)) (rightCol h b.c g).g := by
    apply R.transport
    intro i hi
    change restore b l r (b.c+1+i) = r i
    unfold restore
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
    congr 1
    omega
  exact Nat.le_trans (b.problem.monotone a (J a) (rawPair h b.c b.e g a)
    ⟨realized (C:=leftCol b.c b.e g) ll ha,realized (C:=rightCol h b.c g) rr ha⟩) (p.fit a ha)

theorem intervals_iff (big : 1≤h) :
    (∃ f, Plays (Near S) (h+2) f) ↔ ∃ b : Book S h, ∃ J, Legal b.problem J := by
  constructor
  · rintro ⟨f,p⟩;exact playBook big f p
  rintro ⟨b,J,p⟩
  obtain ⟨g,A⟩ := bookAllocation b p
  exact (decision S (h+2)).mpr ⟨_,g,A⟩

theorem optimal_iff (big : 1≤h) :
    run S (h+2)=true ↔ ∃ b : Book S h, ∃ J, Best b.problem J := by
  rw [run_iff,intervals_iff big]
  constructor
  · rintro ⟨b,J,p⟩; exact ⟨b,optimal p⟩
  rintro ⟨b,J,p⟩; exact ⟨b,J,p.1⟩

#print axioms bookAllocation
#print axioms intervals_iff
#print axioms optimal_iff
end Cooling65.Packing
