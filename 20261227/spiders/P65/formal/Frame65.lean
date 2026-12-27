import CutOrder
import Runs65
namespace Cooling65.Packing

def clearAt (n : Nat) (a : Seg) : Seg := if a.w=0 then ⟨n,0⟩ else a

def carve (n : Nat) (a b : Seg) (ha : a.stop≤n) (hb : b.stop≤n) (ab : Apart a b) : Holes :=
  if p : (clearAt n a).stop ≤ (clearAt n b).x then
    ⟨n,clearAt n a,clearAt n b,p,by unfold clearAt; split <;> simp_all [Seg.stop]⟩
  else
    ⟨n,clearAt n b,clearAt n a,by
      unfold Apart at ab
      unfold Seg.stop at *
      by_cases x : a.w=0 <;> by_cases y : b.w=0 <;>
        simp [clearAt,x,y] at p ⊢ <;> omega,
      by unfold clearAt; split <;> simp_all [Seg.stop]⟩

theorem carve_spec (n : Nat) (a b : Seg) (ha : a.stop≤n) (hb : b.stop≤n) (ab : Apart a b) :
    let H := carve n a b ha hb ab
    H.n=n ∧ H.track.n+a.w+b.w=n ∧ ∀ s, (Apart s H.a ∧ Apart s H.b ↔ Apart s a ∧ Apart s b) := by
  have aw : (clearAt n a).w=a.w := by simp [clearAt];split <;> simp_all
  have bw : (clearAt n b).w=b.w := by simp [clearAt];split <;> simp_all
  have norm (s t : Seg) : Apart s (clearAt n t) ↔ Apart s t := by
    unfold clearAt;split <;> simp_all [Apart]
  have size : a.w+b.w≤n := by unfold Apart Seg.stop at *;omega
  dsimp only
  unfold carve
  split <;> simp only [Holes.track,aw,bw,norm] <;> refine ⟨trivial,by omega,?_⟩
  · intro s;trivial
  · intro s;exact and_comm

variable {S : Spider} {h : Nat} (b : Book S h)
def blank65 : Job := ⟨⟨0,0⟩,⟨0,0⟩⟩
def SlotOK (i : Nat) (A : Job) :=
  Limit b.problem A ∧ (if i=0 then A.l.w=0 ∧ A.r.w=0 else b.problem.cost i A ≤ S.len i)

def secondId := if b.y=b.x then 0 else b.y
def Allowed (A B : Job) := SlotOK b b.x A ∧ SlotOK b (secondId b) B ∧ Independent A B
instance (A B : Job) : Decidable (Allowed b A B) := by
  unfold Allowed SlotOK Independent Limit Apart
  split <;> split <;> infer_instance

structure Frame where
  a : Job
  d : Job
  ok : Allowed b a d

variable {b}
def Frame.L (F : Frame b) := carve b.problem.left F.a.l F.d.l F.ok.1.1.1 F.ok.2.1.1.1 F.ok.2.2.1
def Frame.R (F : Frame b) := carve b.problem.right F.a.r F.d.r F.ok.1.1.2 F.ok.2.1.1.2 F.ok.2.2.2

def selected65 (J : Plan) (i : Nat) := if i=0 then blank65 else J i

theorem pickFrame {J : Plan} (p : Legal b.problem J) :
    Allowed b (selected65 J b.x) (selected65 J (secondId b)) := by
  have slot (i : Nat) (hi : i≤S.arms) : SlotOK b i (selected65 J i) := by
    by_cases z : i=0
    · simp [z,SlotOK,selected65,Limit,blank65,Seg.stop]
    have m := (bookId b i).mpr ⟨by omega,hi⟩
    simp only [SlotOK,selected65,ite_eq_right z]
    exact ⟨p.bound i m,p.fit i m⟩
  have u := b.bx
  have v := b.by'
  refine ⟨slot _ u,slot _ (by unfold secondId;split <;> omega),?_⟩
  by_cases x : b.x=0
  · simp [selected65,x,blank65,Independent,Apart]
  by_cases y : secondId b=0
  · simp [selected65,y,blank65,Independent,Apart]
  have d : b.x≠secondId b := by by_cases q : b.y=b.x <;> simp [secondId,q] at y ⊢ <;> omega
  have t : secondId b≤S.arms := by unfold secondId;split <;> omega
  simp only [selected65,ite_eq_right x,ite_eq_right y]
  exact p.apart _ ((bookId b _).mpr ⟨by omega,u⟩) _ ((bookId b _).mpr ⟨by omega,t⟩) d

#print axioms pickFrame
#print axioms carve_spec
end Cooling65.Packing
