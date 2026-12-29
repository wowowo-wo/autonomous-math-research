import ShiftGraphs.Two
import Mathlib.Data.Fintype.BigOperators

/-! # Prefix representatives and finite exceptional graphs -/
namespace ShiftGraphs
variable {A : Type} {D : A → A → Prop} {n r C q : ℕ} {x y : Word A}

theorem Colors.diameter (h : Colors D n r C q) {E : ℕ} (le : C ≤ E) :
    Colors D n r E q := by
  obtain ⟨c, h⟩ := h
  exact ⟨c, fun x y vx p => (h x y vx p).increase le⟩

theorem Colors.palette (h : Colors D n r C q) {P : ℕ} (le : q ≤ P) :
    Colors D n r C P := by
  obtain ⟨c, h⟩ := h
  refine ⟨fun x => Fin.castLE le (c x), ?_⟩
  intro x y vx p
  apply h _ _ vx
  induction p with
  | refl => exact .refl
  | tail _ step ih =>
    exact .tail ih ⟨step.1, Fin.ext (congrArg (fun a : Fin P => a.val) step.2)⟩

theorem canonical {B : Type} (c : Word A → B) (h : Good D n r C c) :
    ∃ c' : Word A → B, Good D n r C c' ∧
      ∀ x y, (∀ i, i < n → x i = y i) → c' x = c' y := by
  -- If n is zero we use a single representative of all empty windows.
  by_cases an : Nonempty A
  · let w (x : Word A) : Word A := fun i => if i < n then x i else Classical.choice an
    have close (x) (v : Valid D n x) : Near D n 0 x (w x) :=
      ⟨0,0,le_rfl,.stay v fun i hi => by simp [w, hi]⟩
    refine ⟨c ∘ w, ?_, ?_⟩
    · intro x y vx p
      have step {u v : Word A} {m : ℕ} (f : Near D n m u v) :
          Valid D n u ∧ Valid D n v := by
        obtain ⟨_,_,_,f⟩ := f
        exact f.valid
      have go : Valid D n y ∧ Chain D n r c (w x) (w y) := by
        induction p with
        | refl => exact ⟨vx,.refl⟩
        | tail _ g ih =>
          have vv := step g.1
          exact ⟨vv.2,.tail ih.2 ⟨(((close _ vv.1).symm.trans g.1).trans
            (close _ vv.2)).increase (by omega),g.2⟩⟩
      have dx := close _ vx
      exact ((dx.trans (h _ _ (step dx).2 go.2)).trans (close _ go.1).symm).increase (by omega)
    · intro x y e
      apply congrArg c
      funext i
      by_cases hi : i < n
      · simpa [w, hi] using e i hi
      · simp [w, hi]
  · exact ⟨c, h, fun x _ _ => False.elim (an ⟨x 0⟩)⟩

theorem finite_components [Finite A] (D : A → A → Prop) (n r : ℕ) :
    ∃ C, Colors D n r C 2 := by
  classical
  let := Fintype.ofFinite A
  let sig (x : Word A) : Fin n → A := fun i => x i.val
  have bound (p : (Fin n → A) × (Fin n → A)) : ∃ C, ∀ x y : Word A,
      sig x = p.1 → sig y = p.2 → (∃ m, Near D n m x y) → Near D n C x y := by
    by_cases e : ∃ x y m, sig x = p.1 ∧ sig y = p.2 ∧ Near D n m x y
    · obtain ⟨u,v,m,a,b,g⟩ := e
      refine ⟨m, fun x y ax by' _ => ?_⟩
      obtain ⟨l,d,hl,path⟩ := g
      have px : Near D n 0 u x := ⟨0,0,le_rfl, .stay path.valid.1 fun i hi =>
        congrFun (a.trans ax.symm) ⟨i,hi⟩⟩
      have py : Near D n 0 v y := ⟨0,0,le_rfl, .stay path.valid.2 fun i hi =>
        congrFun (b.trans by'.symm) ⟨i,hi⟩⟩
      exact ((px.symm.trans (show Near D n m u v from ⟨l,d,hl,path⟩)).trans py).increase (by omega)
    · refine ⟨0, ?_⟩
      rintro x y ax by' ⟨m, g⟩
      exact False.elim (e ⟨x,y,m,ax,by',g⟩)
  choose F hF using bound
  refine ⟨Finset.univ.sup F, fun _ => 0, ?_⟩
  intro x y vx p
  have walk : ∃ m, Near D n m x y := by
    induction p with
    | refl => exact ⟨0,.refl vx⟩
    | tail _ g ih =>
      obtain ⟨m,f⟩ := ih
      exact ⟨m+r, f.trans g.1⟩
  exact (hF (sig x, sig y) x y rfl rfl walk).increase (Finset.le_sup (f := F) (Finset.mem_univ _))

end ShiftGraphs
