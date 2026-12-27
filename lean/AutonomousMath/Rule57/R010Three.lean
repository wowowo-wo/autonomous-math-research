import R010AllLayers
namespace Sweeps.Three
open Local

def tri : Net where
  sites := List.range 3
  uniq := List.nodup_range
  L := prev 3
  R := nextSite 3
  left := by simp [prev];grind
  right := by simp [nextSite];grind

def Run (W : Schedule) (s : State) := W.flatten.foldl (layer tri) s
def Realize (f : X 3 → X 3) :=
  ∃ W : Schedule, (∀ w ∈ W, Full tri w.flatten) ∧
     ∀ s, trim (Run W s) = f (trim s)

def applyMask (s : X 3) (l : List Nat) : X 3 :=
 fire (fun j => decide (j.val ∈ l)) s

theorem fold (s : State) (w : Sweep) :
    (trim (w.foldl (layer tri) s) : X 3) = w.foldl applyMask (trim s) := by
 induction w generalizing s with
 | nil => rfl
 | cons l w ih =>
   have step : (trim (layer tri s l) : X 3) = applyMask (trim s) l := by
     funext j;simp [trim,layer,tri,applyMask,fire,before,after]
   rw [List.foldl_cons,List.foldl_cons,ih,step]

def valid (w : Sweep) :=
 decide (w.flatten.Nodup ∧ 0 ∈ w.flatten ∧ 1 ∈ w.flatten ∧ 2 ∈ w.flatten) &&
 w.flatten.all (fun j => decide (j<3))
theorem sound {w : Sweep} (h : valid w) : Full tri w.flatten := by
 obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
 obtain ⟨nd,zero,one,two⟩ := of_decide_eq_true h1
 refine ⟨nd,?_⟩
 intro i
 change i ∈ w.flatten ↔ i ∈ List.range 3
 rw [List.mem_range]
 exact ⟨fun e => of_decide_eq_true (List.all_eq_true.mp h2 _ e),fun _ => by grind⟩

def zero : X 3 := fun _ => false
def nat3 (s : X 3) := (s 0).toNat + 2*(s 1).toNat + 4*(s 2).toNat
-- Seven star transpositions suffice. These words came from a BFS but
-- are checked directly for legality and for their action on every input.
def words3 (s : X 3) : Schedule :=
 match nat3 s with
 | 1 => [[[0],[2],[1]], [[2],[0,1]], [[2],[0,1]], [[2],[0,1]], [[1],[2],[0]]]
 | 2 => [[[1],[0],[2]], [[0],[1,2]], [[0],[1,2]], [[0],[1,2]], [[2],[0],[1]]]
 | 3 => [[[1],[2],[0]], [[1,2],[0]], [[1,2],[0]], [[2],[1],[0]], [[0],[1,2]]]
 | 4 => [[[2],[1],[0]], [[1],[2,0]], [[1],[2,0]], [[1],[2,0]], [[0],[1],[2]]]
 | 5 => [[[0],[1],[2]], [[1,2],[0]], [[1,2],[0]], [[1,2],[0]], [[2],[1],[0]]]
 | 6 => [[[2],[0],[1]], [[1,2],[0]], [[1,2],[0]], [[1,2],[0]], [[1],[0],[2]]]
 | 7 => [[[1,2],[0]], [[1,2],[0]], [[1,2],[0]]]
 | _ => []

def answer (a x : X 3) :=
 if bits x = bits zero then bits a else if bits x = bits a then bits zero else bits x

def starTest (a : X 3) :=
 (words3 a).all valid && (words 3).all fun x =>
  bits ((words3 a).flatten.foldl applyMask x) == answer a x

def injectTest (m : X 3) :=
 (words 3).all fun x => (words 3).all fun y =>
  decide (bits (fire m x) = bits (fire m y) → bits x = bits y)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000
theorem verified : (words 3).all starTest && (words 3).all injectTest := by decide +kernel

theorem injFire (m : X 3) : Inject (fire m) := by
 intro x y e
 have good := (Bool.and_eq_true_iff.mp verified).2
 have t := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp good _ (every m))
    _ (every x)) _ (every y)
 exact bits_eq (of_decide_eq_true t (congrArg bits e))

theorem injFold (w : Sweep) : Inject (fun s => w.foldl applyMask s) := by
 induction w with
 | nil => exact fun _ _ e => e
 | cons l w ih =>
   intro x y e
   exact injFire (fun j => decide (j.val ∈ l)) (ih (x := applyMask x l) (y := applyMask y l) e)

theorem converse {f : X 3 → X 3} (hf : Realize f) : Inject f := by
 obtain ⟨w,_,eq⟩ := hf
 have aff : ∀ x : X 3, w.flatten.foldl applyMask x = f x := by
   intro x
   let s : State := fun i => if h : i<3 then x ⟨i,h⟩ else false
   have hs : trim s=x := by funext z;simp [trim,s]
   have e := eq s;unfold Run at e
   rwa [fold,hs] at e
 intro x y e
 apply injFold w.flatten
 dsimp only;rw [aff,aff,e]
open Classical
theorem star (a : X 3) : Realize (exchange zero a) := by
 have ha := List.all_eq_true.mp (Bool.and_eq_true_iff.mp verified).1 _ (every a)
 obtain ⟨legal,corr⟩ := Bool.and_eq_true_iff.mp ha
 refine ⟨words3 a,fun w h => sound (List.all_eq_true.mp legal w h),?_⟩
 intro s;unfold Run;rw [fold]
 apply bits_eq
 have val := eq_of_beq (List.all_eq_true.mp corr _ (every (trim s)))
 have ext : ∀ x y : X 3, bits x = bits y ↔ x=y := fun _ _ => ⟨bits_eq,congrArg bits⟩
 rw [val]
 unfold answer exchange
 simp only [ext]
 split <;> first | rfl | (split <;> rfl)

theorem Realize.cat {f g : X 3 → X 3} (a : Realize f) (b : Realize g) :
    Realize (fun s => g (f s)) := by
 obtain ⟨w,h,e⟩ := a
 obtain ⟨v,k,d⟩ := b
 refine ⟨w++v,?_,?_⟩
 · intro u hu;rcases List.mem_append.mp hu with hx|hx
   · exact h _ hx
   exact k _ hx
 intro s
 unfold Run at *
 rw [List.flatten_append,List.foldl_append,d,e]

theorem swap (a b : X 3) (ab : a ≠ b) : Realize (exchange a b) := by
 by_cases ha : a=zero
 · subst a;exact star b
 by_cases hb : b=zero
 · subst b
   rw [show exchange a zero = exchange zero a by funext x;unfold exchange;grind]
   exact star a
 have h := ((star a).cat (star b)).cat (star a)
 have eq : exchange a b =
   fun s => exchange zero a (exchange zero b (exchange zero a s)) := by
    funext s;unfold exchange;grind
 rw [eq];exact h

theorem realizeEven {f : X 3 → X 3} (h : EvenPerm f) : Realize f := by
 induction h with
 | identity => exact ⟨[],by simp,fun _ => rfl⟩
 | add _ a b c d ab cd ih => exact (ih.cat (swap a b ab)).cat (swap c d cd)

theorem classification (f : X 3 → X 3) : Realize f ↔ Inject f := by
 refine ⟨converse,?_⟩
 intro hf
 let R := fun x y => f x=y
 have rel : Relation R := ⟨fun _ _ _ h g => h.symm.trans g,fun _ _ _ h g => hf (h.trans g.symm)⟩
 obtain ⟨p,hp,e⟩ := extend rel
 have eq : p=f := funext (fun x => e _ _ rfl)
 subst p
 rcases hp.2 with ev|odd
 · exact realizeEven ev
 have ne : zero ≠ (one : X 3) := fun he => Bool.false_ne_true (congrFun he 0)
 have h := (realizeEven (odd _ _ ne)).cat (star one)
 simpa only [exchange_twice] using h
#print axioms classification
end Sweeps.Three



namespace Sweeps.Three
open Classical
theorem bijections (f : X 3 → X 3) :
    Realize f ↔ Inject f ∧ ∀ y, ∃ x, f x = y := by
 rw [classification]
 refine ⟨fun hf => ⟨hf,?_⟩,fun h => h.1⟩
 let R := fun x y => f x=y
 have rel : Relation R := ⟨fun _ _ _ h g => h.symm.trans g,fun _ _ _ h g => hf (h.trans g.symm)⟩
 obtain ⟨p,hp,e⟩ := extend rel
 have eq : p=f := funext (fun x => e _ _ rfl)
 subst p
 intro y
 rcases hp.2 with ev|odd
 · obtain ⟨q,hq⟩ := ev.rightInv;exact ⟨q y,hq y⟩
 have ne : zero ≠ (one : X 3) := fun he => Bool.false_ne_true (congrFun he 0)
 obtain ⟨q,hq⟩ := (odd _ _ ne).rightInv
 let z := exchange zero one y
 have he := congrArg (exchange zero one) (hq z)
 simp only [z,exchange_twice] at he
 exact ⟨q z,he⟩
#print axioms bijections
end Sweeps.Three
