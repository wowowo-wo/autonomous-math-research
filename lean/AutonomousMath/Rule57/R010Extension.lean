import R010Converse
namespace Sweeps
open Classical
variable {n : Nat}
abbrev X (n : Nat) := Bits n
def Inject {α β : Type} (p : α → β) := ∀ ⦃x y⦄, p x = p y → x = y

def Chain (p : X n → X n) :=
 Inject p ∧ (EvenPerm p ∨ ∀ a b, a ≠ b → EvenPerm (fun x => exchange a b (p x)))

theorem Chain.more {p : X n → X n} (h : Chain p) {a b} (ne : a ≠ b) :
    Chain (fun x => exchange a b (p x)) := by
 refine ⟨?_,?_⟩
 · intro x y eq;apply h.1;have he := congrArg (exchange a b) eq
   simpa only [exchange_twice] using he
 rcases h.2 with e|o
 · exact Or.inr (fun c d cd => .add e a b c d ne cd)
 · exact Or.inl (o a b ne)

structure Relation (R : X n → X n → Prop) : Prop where
 forward : ∀ ⦃x y z⦄, R x y → R x z → y=z
 backward : ∀ ⦃x y z⦄, R x z → R y z → x=y

theorem extendOn {R : X n → X n → Prop} (hr : Relation R) (l : List (X n)) :
    ∃ p, Chain p ∧ ∀ x ∈ l, ∀ y, R x y → p x = y := by
 induction l with
 | nil => exact ⟨id,⟨fun _ _ h => h,Or.inl .identity⟩,by simp⟩
 | cons x l ih =>
   obtain ⟨p,hp,h⟩ := ih
   by_cases ex : ∃ y, R x y ∧ p x ≠ y
   · obtain ⟨y,ry,ne⟩ := ex
     refine ⟨_,hp.more ne,?_⟩
     intro u hu v uv
     by_cases ux : u=x
     · subst u;rw [exchange_self];exact hr.forward ry uv
     have hm := (List.mem_cons.mp hu).resolve_left ux
     have sn : p u ≠ p x := fun e => ux (hp.1 e)
     have sy : p u ≠ y := by
       intro e
       apply ux
       apply hr.backward _ ry
       rw [←e,h u hm v uv];exact uv
     unfold exchange;rw [ite_eq_right sn,ite_eq_right sy,h u hm v uv]
   · refine ⟨p,hp,?_⟩
     intro u hu v uv
     rcases List.mem_cons.mp hu with rfl|hh
     · exact Classical.byContradiction (fun ne => ex ⟨_,uv,ne⟩)
     exact h _ hh _ uv

noncomputable def tableOf : (n : Nat) → List (X n)
 | 0 => [fun _ => false]
 | n+1 => [false,true].flatMap fun b =>
     (tableOf n).map fun f i => if h : i.val=0 then b else f ⟨i.val-1,by omega⟩

theorem tableFull (s : X n) : s ∈ tableOf n := by
 induction n with
 | zero =>
   rw [tableOf,List.mem_singleton];funext i;exact Fin.elim0 i
 | succ n ih =>
   rw [tableOf]
   refine List.mem_flatMap.mpr ⟨s 0,by cases s 0 <;> simp,List.mem_map.mpr
      ⟨fun i : Fin n => s i.succ,ih _,?_⟩⟩
   funext i;split
   · apply congrArg s;apply Fin.ext;simp;omega
   · apply congrArg s;apply Fin.ext;simp;omega

theorem extend {R : X n → X n → Prop} (h : Relation R) :
    ∃ p, Chain p ∧ ∀ x y, R x y → p x = y := by
 obtain ⟨p,hp,he⟩ := extendOn h (tableOf _)
 exact ⟨p,hp,fun x => he x (tableFull _)⟩
end Sweeps
