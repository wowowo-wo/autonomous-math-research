import CompletionSets.PatternTriangle
import CompletionSets.Shortcut

/-! # Obtaining the greatest completion from connected observations -/

namespace CompletionSets
noncomputable section
open scoped Classical
variable {X : Type*}

namespace Pattern
open Finset
variable {P : Spec X} {B : Data P} {d e : Table X} {x y z : X}
  {k l n m r s : ℕ} {a b u v : ℝ}

variable {A : Data P}

def paths (A : Data P) (x y : X) : Set ℝ :=
  {a | ∃ k u, Route A (fun _ _ => 0) x y k 0 a u 0}

def Connected (A : Data P) : Prop := ∀ x y, (paths A x y).Nonempty

def ceiling (A : Data P) (x y : X) := sInf (paths A x y)

theorem below (h : Connected A) (f : Satisfies P A d) (x y : X) :
    d x y ≤ ceiling A x y := by
  apply le_csInf (h x y)
  rintro _ ⟨k,u,w⟩
  exact w.fresh f (by decide) rfl

theorem ceiling_path (f : Satisfies P A d)
    (w : Route A (fun _ _ => 0) x y k 0 a u 0) : ceiling A x y ≤ a := by
  refine csInf_le ⟨d x y,?_⟩ ⟨_,_,w⟩
  rintro _ ⟨j,v,q⟩
  exact q.fresh f (by decide) rfl

theorem ceiling_symm (h : Connected A) (f : Satisfies P A d) (x y : X) :
    ceiling A x y ≤ ceiling A y x := by
  apply le_csInf (h y x)
  rintro _ ⟨k,u,w⟩
  have rev {i j : X} {l n : ℕ} {b v : ℝ}
      (q : Route A (fun _ _ => 0) i j l n b v 0) :
      Route A (fun _ _ => 0) j i l n b v 0 := by
    have gen {r : ℕ} (p : Route A (fun _ _ => 0) i j l n b v r) (hr : r = 0) :
        Route A (fun _ _ => 0) j i l n b v r := by
      clear q
      induction p with
      | nil => exact .nil _
      | @cons i j z n a u r k m b v s edge tail ih =>
        have ee : Arc A (fun _ _ => 0) j i n a u r := by
          cases edge with
          | up ne h => rw [A.us,P.ds]; exact .up ne.symm (P.es _ _ h)
          | lo ne h => rw [A.ls,P.ds]; exact .lo ne.symm (P.es _ _ h)
          | _ => omega
        simpa only [add_comm m n,add_comm b a,add_comm v u,add_comm s r]
          using (ih (by omega)).append ee.single
    exact gen q rfl
  exact ceiling_path f (rev w)

theorem ceiling_fit (h : Connected A) (f : Satisfies P A d) :
    Satisfies P A (ceiling A) := by
  refine ⟨⟨⟨fun x y => (f.1.nn _ _).trans (below h f x y),?_,?_,?_⟩,?_⟩,?_⟩
  · intro x
    exact le_antisymm (ceiling_path f (.nil _)) ((f.1.nn _ _).trans (below h f _ _))
  · exact fun x y => le_antisymm (ceiling_symm h f x y) (ceiling_symm h f y x)
  · intro x y z
    apply sub_le_iff_le_add.mp
    refine le_csInf (h x y) ?_
    rintro _ ⟨j,v,w⟩
    rw [sub_le_iff_le_add]
    apply sub_le_iff_le_add'.mp
    refine le_csInf (h y z) ?_
    rintro _ ⟨k,u,q⟩
    exact sub_le_iff_le_add'.mpr (ceiling_path f (w.append q))
  · exact fun {_ _} ne => (f.1.pos ne).trans_le (below h f _ _)
  exact fun x y ne obs => ⟨(f.2 x y ne obs).1.trans (below h f x y),
    ceiling_path f (Arc.up ne obs).single⟩

end Pattern

end
end CompletionSets
