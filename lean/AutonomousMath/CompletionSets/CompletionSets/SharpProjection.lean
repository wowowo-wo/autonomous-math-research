import CompletionSets.Projection
import CompletionSets.NecessityMatching

/-! # Sharpness for the greatest nearest completion -/

namespace CompletionSets.Example
noncomputable section
open Necessity

def P (x y : Fin 3) := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)

def pair (h : ℝ) := box P (fun _ => 1) h
def equilateral (h : ℝ) := box (X := Fin 3) (fun _ _ => False) (fun _ => 1) h

theorem pair_matching : Matching P where
  symm := by rintro x y (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp [P]
  unique := by
    rintro x y z (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp [P] <;> exact Eq.symm

theorem pair_sharp : Sharp (pair 1) (pair 5) :=
  box_sharp pair_matching ⟨by norm_num,fun _ => le_rfl,fun _ => by norm_num,fun _ => rfl⟩

theorem equilateral_strict {h : ℝ} (a : 1 ≤ h) : Strict (equilateral h) :=
  box_strict ⟨by simp,by simp⟩ ⟨a,fun _ => le_rfl,fun _ => a,fun _ => rfl⟩

theorem realized {h k : ℝ} (a : 1 ≤ h) (cap : k ≤ 5) (sum : k = 2*h-1) :
    Nearest (pair 1) (pair 5) (equilateral h) (h-1) ∧
    project (pair 5) (equilateral h) (h-1) = pair k := by
  have low : 1 ≤ k := by linarith
  have fit : Fits (pair 1) (pair 5) (pair k) := by
    refine ⟨box_strict pair_matching ⟨low,fun _ => le_rfl,fun _ => low,fun _ => rfl⟩,?_⟩
    intro x y
    simp only [pair,box]
    split_ifs <;> simp [low,cap]
  have close : Within (fun _ _ => h-1) (equilateral h) (pair k) := by
    intro x y
    simp only [equilateral,pair,box,ite_false]
    split_ifs <;> constructor <;> linarith
  have pass := room.of_fit (by linarith : 0 ≤ h-1) fit close
  obtain ⟨good,near,large⟩ := projection pair_sharp (equilateral_strict a) pass
  constructor
  · refine ⟨pass,fun r hr => ?_⟩
    have bound := (hr.2 0 1).2
    norm_num [equilateral,pair,box,P] at bound
    linarith
  funext x y
  apply le_antisymm _ (large _ fit close x y)
  have hb := (good.2 x y).2
  have hc := (near x y).2
  unfold pair equilateral at hb hc ⊢
  simp only [box,ite_false] at hb hc ⊢
  split_ifs at * <;> linarith

theorem sharp_two :
    Within (fun _ _ => 1) (equilateral 2) (equilateral 3) ∧
    Nearest (pair 1) (pair 5) (equilateral 2) 1 ∧
    Nearest (pair 1) (pair 5) (equilateral 3) 2 ∧
    project (pair 5) (equilateral 3) 2 0 2 - project (pair 5) (equilateral 2) 1 0 2 = 2 := by
  have h := realized (h:=2) (k:=3) (by norm_num) (by norm_num) (by norm_num)
  have g := realized (h:=3) (k:=5) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h g
  refine ⟨?_,h.1,g.1,?_⟩
  · intro x y
    simp only [equilateral,box,ite_false]
    split_ifs <;> norm_num
  rw [h.2,g.2]
  norm_num [pair,box,P]

end
end CompletionSets.Example
