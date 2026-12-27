import Tickets

namespace Cooling65.Packing

abbrev Pos := Nat × Nat
structure Factory where
  options : Pos → List (Group × Pos)
  final : Pos → Bool

def online (M : Factory) (e R : Nat) : Nat → Nat → Pos → List Nat → Store → Bool
  | 0,_,_,_,_ => false
  | fuel+1,k,p,xs,S =>
    (decide (k<R ∧ Done (S 3)) && (M.options p).any (fun item =>
      online M e R fuel (k+1) item.2 xs (pushFront item.1 S))) ||
    match xs with
    | [] => M.final p && decide (k=R ∧ ∀ i : Fin 4, Done (S i))
    | L::ys => online M e R fuel k p ys S ||
      (List.finRange 4).any (fun i =>
        decide (i.val < k) && (List.finRange 7).any (fun a =>
          online M e R fuel k p ys (put S i (takeArm e L (S i) a))))

-- All legal ways of declaring R groups. Only the two progress indices
-- are retained while running online; G is a mathematical witness.
inductive Trace (M : Factory) (G : Store) (R : Nat) : Nat → Pos → Prop
  | finish {p} : M.final p=true → Trace M G R R p
  | load {p q k} : k<R → (G k,q)∈M.options p → Trace M G R (k+1) q → Trace M G R k p

variable {G G' S : Store} {e R k fuel : Nat} {p : Pos} {M : Factory} {xs : List Nat}

theorem traceChange (t : Trace M G R k p) (h : ∀ j, k≤j → G j=G' j) : Trace M G' R k p := by
  induction t with
  | finish done => exact .finish done
  | @load p q k lt item _ ih =>
    rw [h k (Nat.le_refl _)] at item
    exact .load lt item (ih (fun j hj => h j (by omega)))

theorem changeWindow (u : Window G e R k xs S) (h : ∀ j, k≤j → G j=G' j) :
    Window G' e R k xs S := by
  induction u with
  | finish d => exact .finish d
  | discard _ ih => exact .discard (ih h)
  | @load k S xs lt out _ ih =>
    apply Window.load lt out
    rw [←h k (Nat.le_refl _)]
    exact ih (fun j hj => h j (by omega))
  | serve a hi ik _ ih => exact .serve a hi ik (ih h)

theorem onlineSound (ok : online M e R fuel k p xs S=true) :
    ∃ G, Trace M G R k p ∧ Window G e R k xs S := by
  induction fuel generalizing k p xs S with
  | zero => simp [online] at ok
  | succ n ih =>
    rw [online.eq_def,Bool.or_eq_true] at ok
    rcases ok with o|t
    · rw [Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at o
      obtain ⟨⟨lt,out⟩,⟨z,q⟩,mem,yes⟩ := o
      obtain ⟨G,tr,w⟩ := ih yes
      have same (j : Nat) (hj : k+1 ≤ j) : G j = put G k z j := by
        unfold put;rw [ite_eq_right (by omega)]
      refine ⟨put G k z,.load lt ?_ (traceChange tr same),.load lt out ?_⟩
      · simp [put,mem]
      simp only [put,ite_true]
      exact changeWindow w same
    cases xs with
    | nil =>
      simp only [Bool.and_eq_true,decide_eq_true_eq] at t
      obtain ⟨final,rfl,d⟩ := t
      exact ⟨fun _ => empty,.finish final,.finish (fun i hi => d ⟨i,hi⟩)⟩
    | cons L ys =>
      simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at t
      rcases t with skip | ⟨i,_,ik,a,_,u⟩
      · obtain ⟨G,tr,w⟩ := ih skip
        exact ⟨G,tr,.discard w⟩
      obtain ⟨G,tr,w⟩ := ih u
      exact ⟨G,tr,.serve a i.isLt ik w⟩

theorem onlineComplete (run : Window G e R k xs S) (tr : Trace M G R k p)
    (fuel : Nat) (enough : R-k+xs.length < fuel) : online M e R fuel k p xs S=true := by
  induction run generalizing fuel p with
  | finish d =>
    have fin : M.final p=true := by cases tr with
      | finish f => exact f
      | load lt _ _ => omega
    cases fuel with
    | zero => omega
    | succ n =>
      rw [online.eq_def,Bool.or_eq_true]
      right
      rw [Bool.and_eq_true]
      exact ⟨fin,decide_eq_true ⟨rfl,fun i => d i i.isLt⟩⟩
  | discard _ ih =>
    cases fuel with
    | zero => omega
    | succ n =>
      simp only [List.length_cons] at enough
      rw [online.eq_def,Bool.or_eq_true]
      right; rw [Bool.or_eq_true]; exact Or.inl (ih tr n (by omega))
  | @load k S xs lt out _ ih =>
    cases fuel with
    | zero => omega
    | succ n =>
      rw [online.eq_def,Bool.or_eq_true]
      left
      rw [Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true]
      cases tr with
      | finish _ => omega
      | @load p q k _ mem tail => exact ⟨⟨lt,out⟩,_,mem,ih tail n (by omega)⟩
  | @serve k S L ys i a hi ik _ ih =>
    cases fuel with
    | zero => omega
    | succ n =>
      simp only [List.length_cons] at enough
      rw [online]
      simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true]
      exact Or.inr (Or.inr ⟨⟨i,hi⟩,by simp,ik,a,by simp,ih tr n (by omega)⟩)

theorem online_iff :
    online M e R (R+xs.length+1) 0 p xs (fun _ => empty)=true ↔
      ∃ G, Trace M G R 0 p ∧ Full e R 0 xs G := by
  constructor
  · intro ok
    obtain ⟨G,tr,w⟩ := onlineSound ok
    exact ⟨G,tr,(window_iff _ _ _ _).mp w⟩
  rintro ⟨G,tr,w⟩
  exact onlineComplete ((window_iff _ _ _ _).mpr w) tr _ (by omega)

theorem onlineAssignments (reg : ∀ G, Trace M G R 0 p → RegularStore R G) :
    online M e R (R+xs.length+1) 0 p xs (fun _ => empty)=true ↔
      ∃ G, Trace M G R 0 p ∧ ∃ ys, ys.map Ticket.length=xs ∧
        assignedOrder R 0 ys ∧ Fits e R G ys := by
  rw [online_iff]
  constructor
  · rintro ⟨G,t,w⟩
    exact ⟨G,t,reconstruct w (reg G t)⟩
  rintro ⟨G,t,ys,rfl,o,f⟩
  exact ⟨G,t,schedule (reg G t) o f⟩

#print axioms onlineAssignments
end Cooling65.Packing

