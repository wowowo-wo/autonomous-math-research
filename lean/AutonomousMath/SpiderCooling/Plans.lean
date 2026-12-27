import Moves
namespace Cooling65.Packing

structure Instance where
  ids : List Nat
  nd : ids.Nodup
  left : Nat
  right : Nat
  e : Nat
  len : Nat → Nat
  cost : Nat → Job → Nat
  monotone : ∀ i a b, Shift a b → cost i b ≤ cost i a

abbrev Plan := Nat → Job

def Regular (s : Instance) (i : Nat) := ∀ a, s.cost i a = price s.e a

def sum (l : List Nat) (f : Nat → Nat) := (l.map f).sum
theorem takeTwo {l : List Nat} {a b : Nat} (ha : a∈l) (hb : b∈l) (ne : a≠b)
    (f : Nat → Nat) : sum l f = f a+f b+sum ((l.erase a).erase b) f := by
  have h := List.perm_cons_erase ha
  have k := List.perm_cons_erase ((List.mem_erase_of_ne (Ne.symm ne)).mpr hb)
  have h' := (h.map f).sum_nat
  have k' := (k.map f).sum_nat
  simp only [List.map_cons,List.sum_cons] at h' k'
  unfold sum; omega

theorem sum_le {l : List Nat} {f g : Nat → Nat} (h : ∀ i∈l, f i≤g i) : sum l f ≤ sum l g := by
  induction l with
  | nil => simp [sum]
  | cons a l ih =>
    have h1 := h a (by simp)
    have h2 := ih (fun i hi => h i (by simp [hi]))
    simp only [sum,List.map_cons,List.sum_cons] at *
    omega

def Independent (a b : Job) := Apart a.l b.l ∧ Apart a.r b.r
theorem Independent.symm {a b : Job} (h : Independent a b) : Independent b a :=
  ⟨h.1.symm,h.2.symm⟩

def Limit (s : Instance) (a : Job) := a.l.stop ≤ s.left ∧ a.r.stop ≤ s.right

structure Legal (s : Instance) (J : Plan) : Prop where
  fit : ∀ i∈s.ids, s.cost i (J i) ≤ s.len i
  bound : ∀ i∈s.ids, Limit s (J i)
  apart : ∀ i∈s.ids, ∀ j∈s.ids, i≠j → Independent (J i) (J j)
  left : sum s.ids (fun i => (J i).l.w) = s.left
  right : sum s.ids (fun i => (J i).r.w) = s.right

def val (s : Instance) (J : Plan) := sum s.ids (fun i => score (J i))
def Best (s : Instance) (J : Plan) := Legal s J ∧ ∀ K, Legal s K → val s J ≤ val s K

variable {s : Instance} {J : Plan}
theorem optimal {J : Plan} (h : Legal s J) : ∃ K, Best s K := by
  by_cases best : ∀ K, Legal s K → val s J ≤ val s K
  · exact ⟨J,h,best⟩
  have e : ∃ K, Legal s K ∧ val s K < val s J := by
    apply Classical.byContradiction
    intro no
    exact best (fun K hk => Nat.le_of_not_gt (fun lt => no ⟨K,hk,lt⟩))
  obtain ⟨K,hk,lt⟩ := e
  exact optimal hk
termination_by val s J

variable {a b : Nat} {P Q : Job} {f g : Seg → Seg}

theorem noExchange (best : Best s J) (ha : a∈s.ids) (hb : b∈s.ids) (ne : a≠b)
    (ex : Exchange (J a) (J b) P Q f g)
    (cp : s.cost a P ≤ s.len a) (cq : s.cost b Q ≤ s.len b) : False := by
  let K := fun i => if i=a then P else if i=b then Q else
    (⟨f (J i).l,g (J i).r⟩ : Job)
  have ka : K a=P := by simp [K]
  have kb : K b=Q := by simp [K,Ne.symm ne]
  have other (i : Nat) (ia : i≠a) (ib : i≠b) : K i=⟨f (J i).l,g (J i).r⟩ := by simp [K,ia,ib]
  have shr (i : Nat) (ia : i≠a) (ib : i≠b) : Shift (J i) (K i) := by
    rw [other i ia ib]; exact ⟨ex.left.shr _,ex.right.shr _⟩
  have ok := best.1
  have bp : Limit s P ∧ Limit s Q := by
    have pa := ok.bound a ha
    have pb := ok.bound b hb
    have := ex.left.limit
    have := ex.right.limit
    unfold Limit at *; omega
  have keep (i : Nat) (hi : i∈s.ids) (ia : i≠a) (ib : i≠b) :
      Independent P (K i) ∧ Independent Q (K i) := by
    have u := ok.apart a ha i hi (Ne.symm ia)
    have v := ok.apart b hb i hi (Ne.symm ib)
    have x := ex.left.safe _ u.1 v.1
    have y := ex.right.safe _ u.2 v.2
    rw [other i ia ib]
    exact ⟨⟨x.1,y.1⟩,⟨x.2,y.2⟩⟩
  let T := (s.ids.erase a).erase b
  have small (i : Nat) (hi : i∈T) : Shift (J i) (K i) := by
    have e := (s.nd.erase a).mem_erase_iff.mp hi
    exact shr i (s.nd.mem_erase_iff.mp e.2).1 e.1
  have rest (funct : Job → Nat) (h : ∀ a b, Shift a b → funct a=funct b) :
      sum T (fun i => funct (K i)) = sum T (fun i => funct (J i)) := by
    exact Nat.le_antisymm (sum_le (fun i hi => Nat.le_of_eq (h _ _ (small i hi)).symm))
      (sum_le (fun i hi => Nat.le_of_eq (h _ _ (small i hi))))
  have legal : Legal s K := by
    constructor
    · intro i hi
      by_cases ia : i=a
      · subst i; rw [ka]; exact cp
      by_cases ib : i=b
      · subst i; rw [kb]; exact cq
      exact Nat.le_trans (s.monotone _ _ _ (shr i ia ib)) (ok.fit i hi)
    · intro i hi
      by_cases ia : i=a
      · subst i; rw [ka]; exact bp.1
      by_cases ib : i=b
      · subst i; rw [kb]; exact bp.2
      have := shr i ia ib
      have := ok.bound i hi
      unfold Limit Shift Earlier Seg.stop at *; omega
    · intro i hi j hj ij
      have pq : Independent P Q := ⟨ex.left.dis,ex.right.dis⟩
      by_cases ia : i=a
      · subst i; rw [ka]
        by_cases jb : j=b
        · rw [jb,kb]; exact pq
        exact (keep j hj (Ne.symm ij) jb).1
      by_cases ib : i=b
      · subst i; rw [kb]
        by_cases ja : j=a
        · rw [ja,ka]; exact pq.symm
        exact (keep j hj ja (Ne.symm ij)).2
      by_cases ja : j=a
      · rw [ja,ka]; exact (keep i hi ia ib).1.symm
      by_cases jb : j=b
      · rw [jb,kb]; exact (keep i hi ia ib).2.symm
      rw [other i ia ib,other j ja jb]
      have r := ok.apart _ ha i hi (Ne.symm ia)
      have t := ok.apart _ hb i hi (Ne.symm ib)
      have u := ok.apart _ ha j hj (Ne.symm ja)
      have v := ok.apart _ hb j hj (Ne.symm jb)
      have w := ok.apart _ hi _ hj ij
      exact ⟨ex.left.both _ _ r.1 t.1 u.1 v.1 w.1,ex.right.both _ _ r.2 t.2 u.2 v.2 w.2⟩
    · rw [←ok.left,takeTwo ha hb ne,takeTwo ha hb ne (fun i => (J i).l.w),ka,kb,ex.left.total]
      exact congrArg (_ + ·) (rest (fun j => j.l.w) (fun _ _ h => h.1.1.symm))
    · rw [←ok.right,takeTwo ha hb ne,takeTwo ha hb ne (fun i => (J i).r.w),ka,kb,ex.right.total]
      exact congrArg (_ + ·) (rest (fun j => j.r.w) (fun _ _ h => h.2.1.symm))
  have contradiction := best.2 K legal
  unfold val at contradiction
  rw [takeTwo ha hb ne,takeTwo ha hb ne (fun i => score (K i)),ka,kb] at contradiction
  have le : sum T (fun i => score (K i)) ≤ sum T (fun i => score (J i)) :=
    sum_le (fun i hi => scoreEarlier (small i hi))
  have := ex.gain
  unfold T at le; omega

#print axioms noExchange
end Cooling65.Packing

