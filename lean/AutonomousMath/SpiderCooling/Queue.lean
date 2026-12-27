import Frontier

namespace Cooling65.Packing

-- Unfilled part of one group. At most three gaps on either side, plus
-- one possible split requirement. Empty intervals have low = high.
structure Gap where
  low : Nat
  high : Nat

structure Group where
  gap : Fin 6 → Gap
  need : Nat

def Done (x : Group) := x.need=0 ∧ ∀ t, (x.gap t).low=(x.gap t).high
instance (x : Group) : Decidable (Done x) := by unfold Done; infer_instance
def empty : Group := ⟨fun _ => ⟨0,0⟩,0⟩
theorem closed : Done empty := ⟨rfl,fun _ => rfl⟩

-- Action six tries to fill the split, other actions greedily fill one
-- gap using a single arm. A failed action is just a skip.
def takeArm (e L : Nat) (z : Group) (a : Fin 7) : Group :=
  if h : a.val<6 then
    let i : Fin 6 := ⟨a.val,h⟩
    let x := z.gap i
    let y : Gap := ⟨min x.high (Advance e x.low L),x.high⟩
    ⟨fun j => if j=i then y else z.gap j,z.need⟩
  else
    ⟨z.gap,if z.need≤L then 0 else z.need⟩

-- Greedily spending a list of arm lengths on one gap is equivalent to
-- being able to fill it with arbitrary intermediate endpoints.
def capped (e x y : Nat) : List Nat → Nat
  | [] => x
  | a::L => capped e (min y (Advance e x a)) y L

theorem capDone (e y : Nat) (L : List Nat) : capped e y y L = y := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have : y ≤ Advance e y a := by unfold Advance; omega
    rw [capped,Nat.min_eq_left this,ih]

theorem reachFloor (e x : Nat) (L : List Nat) : x ≤ Reach e x L := by
  induction L generalizing x with
  | nil => exact Nat.le_refl _
  | cons a L ih =>
    rw [Reach]; exact Nat.le_trans (show x≤Advance e x a by unfold Advance;omega) (ih _)

theorem capped_eq (e x y : Nat) (L : List Nat) (bound : x≤y) :
    capped e x y L = min y (Reach e x L) := by
  induction L generalizing x with
  | nil => rw [capped,Reach];omega
  | cons a L ih =>
    rw [capped,Reach]
    by_cases full : y≤Advance e x a
    · rw [Nat.min_eq_left full,capDone]
      have := reachFloor e (Advance e x a) L
      omega
    rw [Nat.min_eq_right (by omega),ih _ (by omega)]

theorem gapDecision (e x y : Nat) (L : List Nat) (bound : x≤y) :
    capped e x y L = y ↔ Steps e x L y := by
  rw [capped_eq _ _ _ _ bound,greedy]; omega

abbrev Store := Nat → Group
def put (B : Store) (j : Nat) (z : Group) : Store := fun k => if k=j then z else B k
def pushFront (z : Group) (S : Store) : Store := fun i =>
    if i=0 then z else if i<4 then S (i-1) else empty

-- R groups, indexed from 0. k is one plus the greatest index requested so
-- far (or 0 initially). A full table may be addressed arbitrarily far
-- ahead, but may not go back more than three groups.
inductive Full (e R : Nat) : Nat → List Nat → Store → Prop
  | finish {k B} : (∀ j, j<R → Done (B j)) → Full e R k [] B
  | discard {k B L xs} : Full e R k xs B → Full e R k (L::xs) B
  | serve {k B L xs j} (a : Fin 7) : j<R → k≤j+4 →
      Full e R (max k (j+1)) xs (put B j (takeArm e L (B j) a)) →
      Full e R k (L::xs) B

-- S contains the four most recently declared groups in reverse order.
-- Entries past slot three are never inspected.
inductive Window (G : Store) (e R : Nat) : Nat → List Nat → Store → Prop
  | finish {S} : (∀ i, i<4 → Done (S i)) → Window G e R R [] S
  | discard {k S L xs} : Window G e R k xs S → Window G e R k (L::xs) S
  | load {k S xs} : k<R → Done (S 3) →
      Window G e R (k+1) xs (pushFront (G k) S) → Window G e R k xs S
  | serve {k S L xs i} (a : Fin 7) : i<4 → i<k →
      Window G e R k xs (put S i (takeArm e L (S i) a)) → Window G e R k (L::xs) S

structure Rel (G : Store) (k : Nat) (B S : Store) : Prop where
  future : ∀ j, k≤j → B j=G j
  recent : ∀ i, i<4 → i<k → S i=B (k-1-i)
  early : ∀ i, i<4 → k≤i → S i=empty
  retired : ∀ j, j+4<k → Done (B j)

variable {G B S : Store} {e R k : Nat} {xs : List Nat}

theorem initial (G : Store) : Rel G 0 G (fun _ => empty) :=
  ⟨fun _ _ => rfl,by intros;omega,fun _ _ _ => rfl,by intros;omega⟩

theorem loadRel (h : Rel G k B S) (out : Done (S 3)) :
    Rel G (k+1) B (pushFront (G k) S) := by
  constructor
  · exact fun j ge => h.future j (by omega)
  · intro i hi ik
    by_cases iz : i=0
    · subst i
      simp [pushFront,h.future k (Nat.le_refl _)]
    have eq : k-1-(i-1)=k+1-1-i := by omega
    unfold pushFront
    rw [ite_eq_right iz,ite_eq_left hi,h.recent (i-1) (by omega) (by omega),eq]
  · intro i hi ge
    unfold pushFront
    rw [ite_eq_right (by omega),ite_eq_left hi,h.early _ (by omega) (by omega)]
  intro j hj
  by_cases old : j+4<k
  · exact h.retired j old
  rw [h.recent 3 (by omega) (by omega),show k-1-3=j by omega] at out
  exact out

theorem serveRel (h : Rel G k B S) (i j : Nat) (hi : i<4) (ik : i<k)
    (eq : j=k-1-i) (z : Group) : Rel G k (put B j z) (put S i z) := by
  constructor
  · intro a ha
    rw [put,ite_eq_right (show a≠j by omega),h.future _ ha]
  · intro a ha hka
    rw [put,put,h.recent _ ha hka]
    split
    · next e => rw [ite_eq_left (by omega)]
    rw [ite_eq_right (by omega)]
  · intro a ha ge
    rw [put,ite_eq_right (show a≠i by omega),h.early _ ha ge]
  intro a old
  rw [put,ite_eq_right (show a≠j by omega)]
  exact h.retired _ old

theorem weaken (run : Full e R k xs B) {k' : Nat} (le : k'≤k) : Full e R k' xs B := by
  induction run generalizing k' with
  | finish d => exact .finish d
  | discard _ ih => exact .discard (ih le)
  | serve a h g _ ih => exact .serve a h (by omega) (ih (by omega))

theorem past (run : Full e R k xs B) (j : Nat) (jr : j<R) (old : j+4<k) : Done (B j) := by
  induction run with
  | finish d => exact d j jr
  | discard _ ih => exact ih old
  | @serve k B L xs i a ir back _ ih =>
    have d := ih (by omega)
    rw [put,ite_eq_right (show j≠i by omega)] at d
    exact d

theorem sound (run : Window G e R k xs S) (bd : k≤R) (h : Rel G k B S) :
    Full e R k xs B := by
  induction run generalizing B with
  | finish d =>
    apply Full.finish
    intro j jr
    by_cases old : j+4<R
    · exact h.retired j old
    have good := d (R-1-j) (by omega)
    rw [h.recent _ (by omega) (by omega),show R-1-(R-1-j)=j by omega] at good
    exact good
  | discard _ ih => exact .discard (ih bd h)
  | load lt out _ ih => exact weaken (ih (by omega) (loadRel h out)) (by omega)
  | @serve k S L xs i a hi ik _ ih =>
    refine Full.serve (j:=k-1-i) a (by omega) (by omega) ?_
    rw [Nat.max_eq_left (by omega),← h.recent _ hi ik]
    exact ih bd (serveRel h i _ hi ik rfl _)



theorem openUntil {k : Nat} {S : Store} {m : Nat} (km : k≤m) (mr : m≤R) (h : Rel G k B S)
    (retired : ∀ j, j+4<m → Done (B j))
    (next : ∀ S', Rel G m B S' → Window G e R m xs S') : Window G e R k xs S := by
  by_cases eq : k=m
  · subst m; exact next S h
  have clear : Done (S 3) := by
    by_cases small : k≤3
    · rw [h.early _ (by omega) small]; exact closed
    rw [h.recent _ (by omega) (by omega)]
    apply retired
    omega
  exact .load (by omega) clear (openUntil (by omega) mr (loadRel h clear) retired next)
termination_by m-k
decreasing_by omega

theorem complete (run : Full e R k xs B) (bd : k≤R) (h : Rel G k B S) :
    Window G e R k xs S := by
  induction run generalizing S with
  | finish d =>
    apply openUntil bd (Nat.le_refl _) h (fun i hi => d i (by omega))
    intro S' hs
    apply Window.finish
    intro i hi
    by_cases ir : i<R
    · rw [hs.recent _ hi ir]; exact d _ (by omega)
    rw [hs.early _ hi (by omega)]; exact closed
  | discard _ ih => exact .discard (ih bd h)
  | @serve k B L xs j a jr back run ih =>
    let m := max k (j+1)
    have lim : m≤R := by unfold m; omega
    have ret (i : Nat) (hi : i+4<m) : Done (B i) := by
      have d := past run i (by omega) hi
      unfold m at hi
      rw [put,ite_eq_right (show i≠j by omega)] at d
      exact d
    apply openUntil (show k≤m by unfold m;omega) lim h ret
    intro S' hs
    have mj : j<m ∧ m≤j+4 := by unfold m; omega
    let i := m-1-j
    have sm : i<4 := by unfold i;omega
    have im : i<m := by unfold i;omega
    have ji : j=m-1-i := by unfold i;omega
    have val : S' i=B j := (hs.recent _ sm im).trans (congrArg B ji.symm)
    apply Window.serve a sm im
    rw [val]
    exact ih lim (serveRel hs i j sm im ji _)

theorem window_iff (G : Store) (e R : Nat) (xs : List Nat) :
    Window G e R 0 xs (fun _ => empty) ↔ Full e R 0 xs G :=
  ⟨fun h => sound h (Nat.zero_le _) (initial G),
   fun h => complete h (Nat.zero_le _) (initial G)⟩

-- A runnable, fuel-bounded evaluator for fixed group declarations.
-- This version enumerates traces; caching equal states is a separate step.
def test (G : Store) (e R : Nat) : Nat → Nat → List Nat → Store → Bool
  | 0,_,_,_ => false
  | fuel+1,k,xs,S =>
    (decide (k<R ∧ Done (S 3)) && test G e R fuel (k+1) xs (pushFront (G k) S)) ||
    match xs with
    | [] => decide (k=R ∧ ∀ i : Fin 4, Done (S i))
    | L::ys => test G e R fuel k ys S ||
      (List.finRange 4).any (fun i =>
        decide (i.val < k) && (List.finRange 7).any (fun a =>
          test G e R fuel k ys (put S i (takeArm e L (S i) a))))

theorem test_sound {fuel : Nat} (ok : test G e R fuel k xs S=true) :
    Window G e R k xs S := by
  induction fuel generalizing k xs S with
  | zero => simp [test] at ok
  | succ n ih =>
    rw [test.eq_def,Bool.or_eq_true] at ok
    rcases ok with o|t
    · rw [Bool.and_eq_true,decide_eq_true_eq] at o
      exact .load o.1.1 o.1.2 (ih o.2)
    cases xs with
    | nil =>
      simp only [decide_eq_true_eq] at t
      obtain ⟨rfl,d⟩ := t
      exact .finish (fun i hi => d ⟨i,hi⟩)
    | cons L ys =>
      simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at t
      rcases t with skip | ⟨i,_,ik,a,_,u⟩
      · exact .discard (ih skip)
      exact .serve a i.isLt ik (ih u)

theorem test_complete (run : Window G e R k xs S) (fuel : Nat)
    (enough : R-k+xs.length < fuel) : test G e R fuel k xs S=true := by
  induction run generalizing fuel with
  | finish d =>
    cases fuel with
    | zero => omega
    | succ n =>
      rw [test.eq_def,Bool.or_eq_true]
      exact Or.inr (decide_eq_true ⟨rfl,fun i => d i i.isLt⟩)
  | discard _ ih =>
    cases fuel with
    | zero => omega
    | succ n =>
      simp only [List.length_cons] at enough
      rw [test.eq_def,Bool.or_eq_true]
      right; rw [Bool.or_eq_true]; exact Or.inl (ih n (by omega))
  | load lt out _ ih =>
    cases fuel with
    | zero => omega
    | succ n =>
      rw [test.eq_def,Bool.or_eq_true]
      left; rw [Bool.and_eq_true]; exact ⟨decide_eq_true ⟨lt,out⟩,ih n (by omega)⟩
  | @serve k S L ys i a hi ik _ ih =>
    cases fuel with
    | zero => omega
    | succ n =>
      simp only [List.length_cons] at enough
      rw [test]
      simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true]
      exact Or.inr (Or.inr ⟨⟨i,hi⟩,by simp,ik,a,by simp,ih n (by omega)⟩)

theorem test_iff (G : Store) (e R : Nat) (xs : List Nat) :
    test G e R (R+xs.length+1) 0 xs (fun _ => empty)=true ↔ Full e R 0 xs G := by
  rw [←window_iff]
  exact ⟨test_sound,fun run => test_complete run _ (by omega)⟩

#print axioms test_iff
end Cooling65.Packing

