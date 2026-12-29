import Recover.Study

/-! # Learning the whole table before checking it -/
namespace Recover
open Finset Real
open scoped Classical
variable {X : Type} [Fintype X] {U : Domain X} {P : Goal X} {D : ℕ}

theorem learn_row (p : Predictor U P D) (x : X) (B a : Bill X) (S : Domain X)
    (sub : S ⊆ U) (hd : 0 < D) (ha : ∀ d ∈ S, 0 ≤ a d) (hb : ∀ d ∈ S, 0 ≤ B d)
    (fin : ContinueRow p x B a S) :
    Plan P S (fun d => B d + 100*p.funds S d + D + a d * (4*Fintype.card X / D)) := by
  refine (study p x B a S sub hd ha hb fin (t := 0) Fin.elim0 0 (by simp)).mono ?_
  intro d _
  simp [rcost, premium, rowExp, total]
  apply le_of_eq
  ring

noncomputable def paid (a : X → Bill X) (V d : Table X) (F : Finset X) :=
  ∑ x ∈ F, a x d * err d x (V x)

noncomputable def leftCost (a : X → Bill X) (D : ℕ) (d : Table X) (F : Finset X) :=
  ∑ x ∈ F, (D + a x d * (4*Fintype.card X / D))

theorem learn_set (p : Predictor U P D) (B : Bill X) (a : X → Bill X) (S : Domain X)
    (sub : S ⊆ U) (hd : 0 < D) (ha : ∀ x, ∀ d ∈ U, 0 ≤ a x d) (hb : ∀ d ∈ U, 0 ≤ B d)
    (fin : ∀ T, T ⊆ U → ∀ V, Plan P T
      (fun d => B d + 100*p.funds T d + paid a V d univ))
    (F : Finset X) (V : Table X) :
    Plan P S (fun d => B d + 100*p.funds S d + paid a V d (univ \ F) + leftCost a D d F) := by
  induction F using Finset.induction_on generalizing S V with
  | empty => simpa [leftCost] using fin S sub V
  | @insert x F hx ih =>
    let G := univ \ insert x F
    let C : Bill X := fun d => B d + paid a V d G + leftCost a D d F
    have hc : ∀ d ∈ S, 0 ≤ C d := by
      intro d hd'
      have g (z : X) := ha z d (sub hd')
      have u : 0 ≤ paid a V d G := sum_nonneg fun z _ =>
        mul_nonneg (g z) (err_nonneg _ _ _)
      have v : 0 ≤ leftCost a D d F := sum_nonneg fun z _ => by
        have := g z
        positivity
      exact add_nonneg (add_nonneg (hb d (sub hd')) u) v
    have go : ContinueRow p x C (a x) S := by
      intro T k v
      let W : Table X := fun i => if i = x then v else V i
      refine (ih T (k.trans sub) W).mono ?_
      intro d _
      have eq : (univ \ F) = insert x G := by ext i; by_cases e : i = x <;> simp [G,e,hx]
      have g : x ∉ G := by simp [G]
      have pe : paid a W d G = paid a V d G := by
        refine sum_congr rfl fun z hz => ?_
        have e : z ≠ x := by rintro rfl; exact g hz
        simp [W,e]
      have ee : paid a W d (univ \ F) = a x d * err d x v + paid a V d G := by
        rw [eq, ← pe]
        unfold paid
        rw [sum_insert g]
        simp [W]
      rw [ee]
      unfold C
      linarith
    refine (learn_row p x C (a x) S sub hd (fun d h => ha _ d (sub h)) hc go).mono ?_
    intro d _
    unfold C G leftCost
    rw [sum_insert hx]
    linarith

end Recover
