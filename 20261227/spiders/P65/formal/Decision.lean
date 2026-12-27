import Capacity
open Cooling63
namespace Cooling65

variable (S : Spider) (q : Nat)

def Bounded (u : Nat) (g : Nat → Nat) :=
  u ≤ 2*q ∧ (∀ i : Fin q, g i ≤ S.arms) ∧
  (∀ i : Fin q, g i=0 → u=2*stamp q i) ∧
  (∀ i j : Fin q, g i=0 → g j=0 → i=j) ∧
  ∀ a : Fin (S.arms+1), 0<a.val → Required u (stamp q) (assigned q g a) ≤ S.len a

instance (u : Nat) (g : Nat → Nat) : Decidable (Bounded S q u g) := by
  unfold Bounded; infer_instance

theorem bounded_iff (u : Nat) (g : Nat → Nat) :
    Bounded S q u g ↔ Allocation S q u g := by
  constructor
  · rintro ⟨lim,bd,eq,uniq,fit⟩
    exact ⟨lim,fun i iq => bd ⟨i,iq⟩,fun i iq => eq ⟨i,iq⟩,
      fun i iq j jq a b => congrArg Fin.val (uniq ⟨i,iq⟩ ⟨j,jq⟩ a b),
      fun a pos h => fit ⟨a,by omega⟩ pos⟩
  rintro ⟨lim,bd,eq,uniq,fit⟩
  exact ⟨lim,fun i => bd i i.isLt,fun i => eq i i.isLt,
    fun i j a b => Fin.ext (uniq _ i.isLt _ j.isLt a b),
    fun a pos => fit a pos (by omega)⟩

def trial (arms : Nat) : Nat → ((Nat → Nat) → Bool) → Bool
  | 0, test => test (fun _ => 0)
  | n+1, test => (List.range (arms+1)).any fun a =>
      trial arms n (fun f => test (fun i => if i=0 then a else f (i-1)))

theorem trial_iff (arms : Nat) (n : Nat) (test : (Nat → Nat) → Bool) :
    trial arms n test = true ↔
      ∃ f, (∀ i, f i≤arms) ∧ (∀ i, n≤i → f i=0) ∧ test f=true := by
  induction n generalizing test with
  | zero =>
    rw [trial]
    constructor
    · intro h; exact ⟨fun _ => 0,fun _ => Nat.zero_le _,fun _ _ => rfl,h⟩
    rintro ⟨f,_,z,h⟩
    have eq : f = fun _ => 0 := funext (fun i => z i (Nat.zero_le i))
    rw [←eq]; exact h
  | succ n ih =>
    rw [trial,List.any_eq_true]
    constructor
    · rintro ⟨a,ha,h⟩
      have := List.mem_range.mp ha
      obtain ⟨f,bd,z,t⟩ := (ih _).mp h
      refine ⟨fun i => if i=0 then a else f (i-1),?_,?_,t⟩
      · intro i; dsimp only; split
        · omega
        exact bd _
      intro i hi
      simp [show i≠0 by omega,z (i-1) (by omega)]
    rintro ⟨f,bd,z,t⟩
    refine ⟨f 0,List.mem_range.mpr (Nat.lt_succ_of_le (bd _)),(ih _).mpr ?_⟩
    refine ⟨fun i => f (i+1),fun _ => bd _,fun i hi => z _ (by omega),?_⟩
    have e : (fun i => if i=0 then f 0 else f (i-1+1)) = f := by
      funext i; cases i <;> simp
    dsimp only
    rw [e]; exact t

def run : Bool :=
  (List.range (2*q+1)).any (fun u => trial S.arms q (fun f => decide (Bounded S q u f)))

theorem run_iff : run S q = true ↔ ∃ f, Plays (Near S) q f := by
  rw [decision,run,List.any_eq_true]
  constructor
  · rintro ⟨u,_,h⟩
    obtain ⟨f,_,_,ok⟩ := (trial_iff _ _ _).mp h
    exact ⟨u,f,(bounded_iff _ _ _ _).mp (of_decide_eq_true ok)⟩
  rintro ⟨u,g,lim,bd,eq,uniq,fit⟩
  let f := fun i => if i<q then g i else 0
  have agree (i : Nat) (iq : i<q) : f i=g i := by simp [f,iq]
  have same (a : Nat) : assigned q f a = assigned q g a := by
    unfold assigned
    apply List.filter_congr
    intro i hi
    rw [agree i (List.mem_range.mp hi)]
  refine ⟨u,List.mem_range.mpr (by omega),(trial_iff _ _ _).mpr ⟨f,?_,?_,?_⟩⟩
  · intro i; unfold f; split
    · exact bd _ (by assumption)
    omega
  · intro i h; simp [f,show ¬i<q by omega]
  apply decide_eq_true
  apply (bounded_iff _ _ _ _).mpr
  refine ⟨lim,?_,?_,?_,?_⟩
  · intro i h; rw [agree i h]; exact bd _ h
  · intro i h; rw [agree i h]; exact eq _ h
  · intro i h j l; rw [agree i h,agree j l]; exact uniq _ h _ l
  intro a pos le; rw [same]; exact fit _ pos le

#print axioms run_iff
end Cooling65

