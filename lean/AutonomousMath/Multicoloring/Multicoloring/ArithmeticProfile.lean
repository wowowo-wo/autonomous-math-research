import Multicoloring.ArithmeticUpper
import Multicoloring.ArithmeticPowers

/-! Addition circuits interpreted on undirected three-axis graphs. -/
namespace Multicoloring.Arithmetic
open Kneser

variable {ι κ : Type} [Finite ι] [Finite κ] (g : Data ι κ)

theorem Data.profile (M : AddSubmonoid ℕ)
    (hs : ∀ d, (Feasible g.D g.o d 0 ↔ d ∈ M) ∧ Feasible g.D g.o d 1) :
    Profile g.adj 3 M := by
  apply profile_of_bounds
  · intro K _ d n h
    rcases (g.lower_bound h).eq_or_lt with eq|lt
    · subst n
      exact Or.inr ⟨rfl,(hs d).1.mp (g.lower h)⟩
    · exact Or.inl lt
  · rintro d n (lt|⟨rfl,mem⟩)
    · obtain ⟨x,hx⟩ := (hs d).2
      exact (Data.upper (g := g) (s := 1) (d := d) (x := x) hx).mono lt
    · obtain ⟨x,hx⟩ := (hs d).1.mpr mem
      exact Data.upper (g := g) (s := 0) (d := d) (x := x) hx

theorem realization (M : AddSubmonoid ℕ) (hM : M ≠ ⊥) :
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (p : Data I J),
      (∀ {x y}, y ∈ p.adj x → x ∈ p.adj y) ∧ (∀ x, x ∉ p.adj x) ∧
      (∀ x, (p.adj x).Nonempty) ∧ Profile p.adj 3 M := by
  obtain ⟨I,J,_,_,T,o,h⟩ := circuit M hM
  let p : Data I J := ⟨T,o⟩
  exact ⟨I,J,inferInstance,inferInstance,p,fun {_ _} => p.symm,
    p.irrefl,p.nonisolated,p.profile M h⟩

theorem exponential (h : ℕ) :
    Nat.card (Data.Vertex (Fin (h+1)) (Fin h)) = 12 + 43*h ∧
    Profile (chain h).adj 3 (multiples (2^h)) := by
  have exactWidth := (chain_exact h _).mpr (dvd_refl (2^h))
  exact ⟨chain_order h,(chain h).profile _ fun d =>
    ⟨chain_exact h d,exactWidth.round (by positivity) d⟩⟩

end Multicoloring.Arithmetic
