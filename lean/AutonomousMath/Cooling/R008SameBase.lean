import R008Classification
namespace Cooling64.Example
open Cooling63

def p : Comb.Params := ⟨4,2,by decide,by decide⟩
abbrev X := Comb.Point p
abbrev B := Comb.graph p
def singleton (_ _ : Fin 1) := False
instance : DecidableRel singleton := by intro a b; unfold singleton; infer_instance

theorem base : Value (Near B) 3 :=
  (value_iff (Comb.geo p) _).mpr (Comb.exactBase p)

theorem one : Value (ProductNear B singleton) 3 := by
  apply (value_iff (productMetric B singleton (Comb.geo p)) _).mpr
  have e (x y : X × Fin 1) : lex B singleton x y = B.d x.1 y.1 := by
    have h : x.2=y.2 := by omega
    by_cases a : x.1=y.1
    · simp [lex,h,a,Space.self]
    simp [lex,a]
  have v := (value_iff (Comb.geo p) _).mp base
  constructor
  · intro q f w
    apply v.1 q (fun i => (f i).1)
    intro i j ij jq
    have := w i j ij jq
    rw [e] at this
    exact this
  obtain ⟨f,h⟩ := v.2
  refine ⟨fun i => (f i,0), ?_⟩
  intro i j ij jq
  rw [e]
  exact h i j ij jq

def f (i : Nat) : X × Fin 2 :=
  if i=0 then (Comb.stem p 0 (by decide),0)
  else if i=1 then (Comb.stem p 2 (by decide),0)
  else if i=2 then (Comb.stem p 4 (by decide),0)
  else (Comb.stem p 4 (by decide),1)

theorem two : Value (ProductNear B edge) 4 := by
  apply (value_iff (productMetric B edge (Comb.geo p)) _).mpr
  constructor
  · intro q g w
    have h : Witness B.d (q-1) (fun i => (g i).1) := by
      intro i j ij jq
      have z := w i j ij (by omega)
      unfold lex at z
      split at z
      · split at z
        · omega
        split at z
        · omega
        · next a b =>
          exact False.elim (b a)
      dsimp only
      omega
    have := ((value_iff (Comb.geo p) _).mp base).1 _ _ h
    omega
  refine ⟨f, ?_⟩
  intro i j ij jq
  have : (i=0 ∧ j=1) ∨ (i=0 ∧ j=2) ∨ (i=0 ∧ j=3) ∨ (i=1 ∧ j=2) ∨
      (i=1 ∧ j=3) ∨ (i=2 ∧ j=3) := by omega
  rcases this with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide

theorem four : Value (ProductNear B path4) 5 :=
  (value_iff (productMetric B path4 (Comb.geo p)) 5).mpr
    (Comb.exactProduct p path4 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide))

theorem sameBase : Value (Near B) 3 ∧ Value (ProductNear B singleton) 3 ∧
    Value (ProductNear B edge) 4 ∧ Value (ProductNear B path4) 5 :=
  ⟨base,one,two,four⟩

#print axioms sameBase
end Cooling64.Example
