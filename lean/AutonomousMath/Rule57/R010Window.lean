import R010Reduction
namespace Sweeps
namespace Local
variable {d k n : Nat}
-- A finite column alphabet, and the local rules at that alphabet.
def words : (n : Nat) → List (X n)
 | 0 => [fun _ => false]
 | n+1 => [false,true].flatMap fun b =>
     (words n).map fun f i => if h : i.val=0 then b else f ⟨i.val-1,by omega⟩

theorem every (s : X n) : s ∈ words n := by
 induction n with
 | zero =>
   rw [words,List.mem_singleton];funext i;exact Fin.elim0 i
 | succ n ih =>
   rw [words]
   refine List.mem_flatMap.mpr ⟨s 0,by cases s 0 <;> simp,List.mem_map.mpr
      ⟨fun i : Fin n => s i.succ,ih _,?_⟩⟩
   funext i;split
   · apply congrArg s;apply Fin.ext;simp;omega
   · apply congrArg s;apply Fin.ext;simp;omega

def indices (d : Nat) : List (Index d) :=
 [false,true].flatMap fun b => (words d).map fun f => (b,f)
theorem indexAll (i : Index d) : i ∈ indices d := by
 exact List.mem_flatMap.mpr ⟨i.1,by cases i.1 <;> simp,List.mem_map.mpr ⟨_,every i.2,rfl⟩⟩

def before (i : Fin n) : Fin n := ⟨prev n i.val,prev_lt i.isLt⟩
def after (i : Fin n) : Fin n := ⟨nextSite n i.val,by unfold nextSite;split <;> omega⟩
def fire (m x : X n) : X n := fun i =>
  if m i then bit (x (before i)) (x i) (x (after i)) else x i

def bits (x : X n) : List Bool := (List.finRange n).map x
theorem bits_eq {x y : X n} (h : bits x = bits y) : x=y := by
 funext i
 exact (List.map_inj_left.mp h) _ (List.mem_finRange i)

def side (m x : X (d+4)) : List Bool :=
 if h : d = 4 then
   [x ⟨0,by omega⟩,x ⟨7,by omega⟩,
    m ⟨0,by omega⟩ && x ⟨1,by omega⟩,m ⟨7,by omega⟩ && x ⟨6,by omega⟩]
 else []

def signature (m x : X (d+4)) := (bits (fire m x),side m x)

def pairs (m : X (d+4)) : Array (X (d+4) × X (d+4)) := Id.run do
 let mut dict : Std.HashMap (List Bool × List Bool) (X (d+4)) := {}
 let mut out := #[]
 for x in words (d+4) do
   let key := signature m x
   match dict[key]? with
   | none => dict := dict.insert key x
   | some y =>
     dict := dict.erase key
     out := out.push (x,y)
 return out

def number (i : Index d) : Nat :=
 (i.1 :: bits i.2).foldl (fun a b => 2*a + b.toNat) 0

def lookup (P : Array (X (d+4) × X (d+4))) (i : Index d) (b : Bool) :=
 let (x,y) := P[number i]?.getD (one,one)
 if b then y else x

def code (x : X n) := (bits x).foldl (fun a b => 2*a+b.toNat) 0
def label (i : Index d) := (i.1,bits i.2)

def certify (m : X (d+4)) (a : Index d → Bool → X (d+4)) : Bool :=
 let P := indices d
 let indexed := P.map fun i => (label i,code (a i false),code (a i true))
 P.all (fun i => signature m (a i false) == signature m (a i true)) &&
 indexed.all (fun u =>
    u.2.1 != u.2.2 && indexed.all (fun v =>
      u.1 == v.1 || (u.2.1 != v.2.1 && u.2.1 != v.2.2 && u.2.2 != v.2.1 && u.2.2 != v.2.2)))

def center (d : Nat) : Fin (d+4) :=
  ⟨if d=4 then 3 else 0,by split <;> omega⟩

def checkAt (d : Nat) :=
 (words (d+4)).all fun m =>
  !(m (center d) && m (after (center d))) || certify m (lookup (pairs m))
theorem checked : (List.range 5).all checkAt = true := by native_decide
end Local
end Sweeps

namespace Sweeps.Local
variable {d : Nat}
def Good (m : X (d+4)) (a : Index d → Bool → X (d+4)) :=
 (∀ ⦃i b j c⦄, a i b = a j c → i=j ∧ b=c) ∧
 (∀ i, fire m (a i false) = fire m (a i true) ∧ side m (a i false) = side m (a i true))

theorem unpack {m : X (d+4)} {a : Index d → Bool → X (d+4)}
    (h : certify m a) : Good m a := by
 unfold certify at h
 dsimp only at h
 obtain ⟨tie,dis⟩ := Bool.and_eq_true_iff.mp h
 let e := fun i => (label i,code (a i false),code (a i true))
 have mem : ∀ i, e i ∈ (indices d).map e :=
   fun i => List.mem_map.mpr ⟨_,indexAll i,rfl⟩
 constructor
 · intro i b j c h
   have hi := List.all_eq_true.mp dis _ (mem i)
   obtain ⟨hne,rest⟩ := Bool.and_eq_true_iff.mp hi
   have u := List.all_eq_true.mp rest _ (mem j)
   simp [e] at u hne
   have eq := congrArg code h
   rcases u with same|different
   · have ij : i=j := Prod.ext (show i.1=j.1 from congrArg (fun q : Bool × List Bool => q.1) same) (bits_eq (congrArg (fun q : Bool × List Bool => q.2) same))
     subst j
     cases b <;> cases c <;> grind
   · cases b <;> cases c <;> grind
 · intro i
   have he := eq_of_beq (List.all_eq_true.mp tie _ (indexAll i))
   exact ⟨bits_eq (congrArg Prod.fst he),congrArg Prod.snd he⟩

theorem goodWindow (hd : d ≤ 4) (m : X (d+4))
    (x : m (center d)) (y : m (after (center d))) :
    ∃ a, Good m a := by
 have h1 := List.all_eq_true.mp checked d (List.mem_range.mpr (by omega))
 have h2 := List.all_eq_true.mp h1 _ (every m)
 exact ⟨_,unpack (by simpa [x,y] using h2 : certify m (lookup (pairs m)))⟩
end Sweeps.Local
