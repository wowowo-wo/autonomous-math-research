import R009Saturate9
namespace Hex.Bands
open Tree
def slots (y z u : V) : List V :=
  (dirs.map (add u)).filter fun x =>
    decide (x ∉ dirs ∧ sub x y ∉ dirs ∧ x ≠ z)
def rising (l : List V) := l.filter (fun x => decide (x.2 < 0))

def check (y z : V) : Prop :=
  ∀ i j : D, let U := slots y z (off i)
             let V₁ := slots y z (off j)
             U.length < 3 ∨ V₁.length < 2 ∨ (rising U).length < 2 ∨
               (U ++ rising V₁).eraseDups.length < 4 ∨ (U ++ V₁).eraseDups.length < 5

set_option maxHeartbeats 3000000 in
theorem screen : check (0,1) (2,-1) ∧ check (-1,1) (-1,-1) := by
  unfold check
  decide +kernel

theorem accessible {p q z c x : V} (step : Adj c x)
    (openA : ¬Adj p x) (openB : ¬Adj q x) (ne : x ≠ z) :
    sub x p ∈ slots (sub q p) (sub z p) (sub c p) := by
  have u : sub (sub x p) (sub q p) = sub x q :=
    Prod.ext (by simp [sub]; omega) (by simp [sub]; omega)
  have v : sub x p ≠ sub z p := by
    intro e
    simp [sub] at e
    exact ne (Prod.ext (by omega) (by omega))
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ⟨sub x c,step,?_⟩,?_⟩
  · apply Prod.ext <;> simp [sub,add] <;> omega
  · rw [decide_eq_true_eq,u]
    exact ⟨openA,openB,v⟩
#print axioms screen
end Hex.Bands
