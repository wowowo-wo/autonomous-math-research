import Rips.GraphBall
import Mathlib.Data.Fintype.Fin

namespace Rips.Lower
open Classical Finset
variable {A : Type} [AddCommGroup A] {n : ℕ}

def pathGraph (n : ℕ) (A : Type) [AddCommGroup A] : Graph (Fin n) A :=
  fun x y a => a = 0 ∧ (x.val + 1 = y.val ∨ y.val + 1 = x.val)

theorem path_sym : Sym (pathGraph n A) := by
  rintro x y a ⟨rfl,h⟩
  exact ⟨neg_zero,h.symm⟩

private theorem path_zero {x y : Fin n} {k : ℕ} {a : A}
    (h : Route (pathGraph n A) k x y a) : a = 0 := by
  induction h with
  | nil => rfl
  | cons e _ ih => rw [e.1,ih,zero_add]

theorem path_safe (g : ℕ) : Safe (pathGraph n A) g := fun _ _ _ h _ => path_zero h

theorem path_degree (x : Fin n) : deg (pathGraph n A) x ≤ 2 := by
  let B := adj (pathGraph n A) x
  have sub : B.image Fin.val ⊆ {x.val+1,x.val-1} := by
    intro a ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
    obtain ⟨_,_,e⟩ := (mem_filter.mp hy).2
    simp only [mem_insert,mem_singleton]
    omega
  change B.card ≤ 2
  rw [← card_image_of_injective B Fin.val_injective]
  exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))

private theorem path_to (z : Fin n) (hz : z.val = 0) (x : Fin n) :
    ∃ m, Route (pathGraph n A) m x z 0 := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    by_cases e : x.val = 0
    · rw [show x = z by omega]
      exact ⟨0,.nil _⟩
    let y : Fin n := ⟨x.val-1,by omega⟩
    have lt : y < x := by change x.val-1 < x.val; omega
    obtain ⟨m,h⟩ := ih y lt
    have a : pathGraph n A x y 0 := ⟨rfl,Or.inr (by change x.val-1+1 = x.val; omega)⟩
    exact ⟨m+1,by simpa using Route.cons a h⟩

theorem path_connected (x y : Fin n) : ∃ m, Route (pathGraph n A) m x y 0 := by
  let z : Fin n := ⟨0,Nat.zero_lt_of_lt x.isLt⟩
  obtain ⟨a,h⟩ := path_to (A := A) z rfl x
  obtain ⟨b,k⟩ := path_to (A := A) z rfl y
  exact ⟨a+b,by simpa using h.append (k.reverse path_sym)⟩

end Rips.Lower
