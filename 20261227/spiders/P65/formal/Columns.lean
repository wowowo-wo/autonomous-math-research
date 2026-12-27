import Bridge
namespace Cooling65.Packing
-- For ranks 1 through n, g i denotes the owner of rank i+1.
structure Column where
  n : Nat
  g : Nat → Nat

variable (C : Column)

def members (a : Nat) := assigned C.n C.g a
def width (a : Nat) := (members C a).length
def last (a : Nat) :=
  if h : members C a=[] then 0 else (members C a).max h + 1

theorem lastBound (a : Nat) : last C a ≤ C.n := by
  unfold last
  split
  · omega
  · next h =>
    have := (mem C.n C.g a _).mp (List.max_mem h)
    omega

theorem owned (i : Nat) (hi : i<C.n) : i < last C (C.g i) := by
  have h : i∈members C (C.g i) := (mem _ _ _ _).mpr ⟨hi,rfl⟩
  unfold last
  split
  · next e => rw [e] at h; contradiction
  · exact Nat.lt_succ_of_le (List.le_max_of_mem h)

theorem peak (a : Nat) (pos : 0<width C a) : C.g (last C a-1)=a := by
  unfold width at pos
  have nz := List.length_pos_iff.mp pos
  unfold last
  rw [dite_eq_right nz,Nat.add_sub_cancel]
  exact ((mem _ _ _ _).mp (List.max_mem nz)).2

theorem count_disjoint {I : List Nat} {P Q R : Nat → Bool}
    (dis : ∀ i∈I, P i=true → Q i=true → False)
    (sub : ∀ i∈I, P i=true ∨ Q i=true → R i=true) :
    I.countP P + I.countP Q ≤ I.countP R := by
  induction I with
  | nil => simp
  | cons x I ih =>
    have h := ih (fun i hi => dis i (by simp [hi])) (fun i hi => sub i (by simp [hi]))
    have dx := dis x (by simp)
    have sx := sub x (by simp)
    rw [List.countP_cons,List.countP_cons,List.countP_cons]
    cases px : P x <;> cases qx : Q x <;> cases rx : R x <;>
      simp [px,qx,rx] at dx sx ⊢ <;> omega

def start (a : Nat) :=
  (List.range C.n).countP (fun i => decide (last C (C.g i)<last C a))

theorem stopped (a : Nat) (R : Nat → Bool)
    (ok : ∀ i, i<C.n → last C (C.g i) ≤ last C a → R i=true) :
    start C a+width C a ≤ (List.range C.n).countP R := by
  unfold start width members assigned
  rw [← List.countP_eq_length_filter]
  apply count_disjoint
  · intro i _ p q
    simp at p q
    rw [q] at p; omega
  intro i hi h
  apply ok i (List.mem_range.mp hi)
  simp at h
  rcases h with p|q
  · omega
  rw [q]; omega

theorem noLater (a : Nat) : start C a+width C a ≤ last C a := by
  let R := fun i => decide (i<last C a)
  have h := stopped C a R (fun i hi lim => by have := owned C i hi; simp [R]; omega)
  rw [List.countP_eq_length_filter] at h
  have sub : (List.range C.n).filter R ⊆ List.range (last C a) := by
    intro i hi
    exact List.mem_range.mpr (of_decide_eq_true (List.mem_filter.mp hi).2)
  have nd : ((List.range C.n).filter R).Nodup :=
    List.nodup_range.sublist List.filter_sublist
  have len := nd.length_le_of_subset sub
  rw [List.length_range] at len; omega

def compact (a : Nat) : Seg := ⟨start C a,width C a⟩
def raw (a : Nat) : Seg := ⟨last C a-width C a,width C a⟩

theorem earlier (a : Nat) : Earlier (raw C a) (compact C a) :=
  ⟨rfl,show start C a≤last C a-width C a by have := noLater C a; omega⟩

theorem disjoint (a b : Nat) (ne : a≠b) : Apart (compact C a) (compact C b) := by
  have order (x y : Nat) (lt : last C x<last C y) :
      (compact C x).stop ≤ (compact C y).x := by
    unfold compact Seg.stop
    exact stopped C x _ (fun i _ lim => decide_eq_true (Nat.lt_of_le_of_lt lim lt))
  by_cases l : last C a<last C b
  · exact Or.inr (Or.inr (Or.inl (order _ _ l)))
  by_cases r : last C b<last C a
  · exact Or.inr (Or.inr (Or.inr (order _ _ r)))
  by_cases wa : width C a=0
  · exact Or.inl wa
  by_cases wb : width C b=0
  · exact Or.inr (Or.inl wb)
  have pa := peak C a (by omega)
  rw [show last C a=last C b by omega,peak C b (by omega)] at pa
  exact False.elim (ne pa.symm)

def num (L : List Nat) (a : Nat) := L.countP (fun i => decide (C.g i=a))

theorem totalAux (ids : List Nat) (nd : ids.Nodup) (L : List Nat)
    (valid : ∀ i∈L, C.g i∈ids) : sum ids (num C L)=L.length := by
  induction L with
  | nil =>
    unfold sum num
    clear valid nd
    induction ids with
    | nil => rfl
    | cons i l ih => simp at ih; simp [ih]
  | cons x L ih =>
    have gx := valid x (by simp)
    have q := ih (fun i h => valid i (by simp [h]))
    have split (f : Nat → Nat) :
        sum ids f=f (C.g x)+sum (ids.erase (C.g x)) f := by
      simpa only [sum,List.map_cons,List.sum_cons] using
        ((List.perm_cons_erase gx).map f).sum_nat
    have same : sum (ids.erase (C.g x)) (num C (x::L))=sum (ids.erase (C.g x)) (num C L) := by
      unfold sum
      apply congrArg List.sum
      apply List.map_congr_left
      intro a ha
      have ne := (nd.mem_erase_iff.mp ha).1
      simp [num,Ne.symm ne]
    rw [split,same,List.length_cons]
    rw [split] at q
    simp only [num,List.countP_cons] at *
    simp; omega

theorem total (ids : List Nat) (nd : ids.Nodup) (valid : ∀ i, i<C.n → C.g i∈ids) :
    sum ids (fun a => (compact C a).w)=C.n := by
  have z := totalAux C ids nd (List.range C.n) (fun i hi => valid i (List.mem_range.mp hi))
  change sum ids (fun a => width C a)=C.n
  have e : (fun a => width C a)=num C (List.range C.n) := by
    funext a
    simp only [width,members,assigned,num,List.countP_eq_length_filter]
  rw [e,z,List.length_range]

def both (l r : Column) : Plan := fun i => ⟨compact l i,compact r i⟩

theorem intervalize (s : Instance) (l r : Column) (left : l.n=s.left) (right : r.n=s.right)
    (vl : ∀ i, i<l.n → l.g i∈s.ids) (vr : ∀ i, i<r.n → r.g i∈s.ids)
    (fit : ∀ i∈s.ids, s.cost i ⟨raw l i,raw r i⟩ ≤ s.len i) : Legal s (both l r) := by
  constructor
  · intro i hi
    exact Nat.le_trans (s.monotone _ _ _ ⟨earlier l i,earlier r i⟩) (fit i hi)
  · intro i _
    exact ⟨Nat.le_trans (noLater l i) (Nat.le_trans (lastBound l i) (Nat.le_of_eq left)),
      Nat.le_trans (noLater r i) (Nat.le_trans (lastBound r i) (Nat.le_of_eq right))⟩
  · exact fun i _ j _ ne => ⟨disjoint l i j ne,disjoint r i j ne⟩
  · exact (total l _ s.nd vl).trans left
  · exact (total r _ s.nd vr).trans right

#print axioms intervalize
end Cooling65.Packing

