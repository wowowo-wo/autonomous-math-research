import RootedBallCounts.LowerBlockShort

/-! Every isomorphism of the regular graphs induces an isomorphism
of the input graphs, independently of the incidence numbering. -/

namespace RootedBallCounts.Block
open SimpleGraph
variable {A B : Type} {G : SimpleGraph A} {H : SimpleGraph B} {d : ℕ}
variable {p : Ports G d} {q : Ports H d}

theorem Short.map (e : G ≃g H) {x y : A} (h : Short G x y) : Short H (e x) (e y) := by
  obtain ⟨h,u,v,w,z,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := h
  exact ⟨e.map_adj_iff.mpr h,e u,e v,e w,e z,e.map_adj_iff.mpr h₁,e.map_adj_iff.mpr h₂,
    e.map_adj_iff.mpr h₃,e.map_adj_iff.mpr h₄,e.map_adj_iff.mpr h₅,
    e.injective.ne h₆,e.injective.ne h₇,e.injective.ne h₈⟩

variable (e : graph p ≃g graph q) (hd : 3 ≤ d)
include hd e

private theorem inside_map {x y} (h : Inside p x y) : (e x).1 = (e y).1 :=
  ((short_iff hd).mp ((h.short hd).map e)).1

private theorem same_side (a : A) (i j : Fin d) (s : Bool) :
    (e (a,i,s)).1 = (e (a,j,s)).1 := by
  obtain ⟨k,hk,hl⟩ := three hd i j
  have h₁ : Inside p (a,i,s) (a,k,!s) := ⟨rfl,by simp,Or.inl hk.symm⟩
  have h₂ : Inside p (a,j,s) (a,k,!s) := ⟨rfl,by simp,Or.inl hl.symm⟩
  exact (inside_map e hd h₁).trans (inside_map e hd h₂).symm

theorem same_block {x y : Site A d} (h : x.1 = y.1) : (e x).1 = (e y).1 := by
  rcases x with ⟨a,i,s⟩
  rcases y with ⟨b,j,t⟩
  change a = b at h
  subst b
  by_cases he : s = t
  · subst t; exact same_side e hd a i j s
  obtain ⟨k,hk,_⟩ := three hd j j
  have hh : Inside p (a,k,s) (a,j,t) := ⟨rfl,he,Or.inl hk⟩
  exact (same_side e hd a i k s).trans (inside_map e hd hh)

private theorem projects {x y : Site A d} (h : G.Adj x.1 y.1) :
    H.Adj (e x).1 (e y).1 := by
  let u : Site A d := (x.1,p x.1 ⟨y.1,h⟩,false)
  let v : Site A d := (y.1,p y.1 ⟨x.1,h.symm⟩,false)
  have h₁ : (graph p).Adj u v := Or.inr (through p h false)
  have h₂ : Link q (e u) (e v) := by
    apply Or.resolve_left (e.map_adj_iff.mpr h₁)
    intro hi
    have hb := same_block e.symm hd hi.1
    rw [RelIso.symm_apply_apply,RelIso.symm_apply_apply] at hb
    exact h.ne hb
  rw [same_block e hd (x := x) (y := u) rfl,same_block e hd (x := y) (y := v) rfl]
  exact h₂.adj

theorem recover : Nonempty (G ≃g H) := by
  let r : Fin d × Bool := (⟨0,by omega⟩,false)
  let f (x : A) := (e (x,r)).1
  let g (y : B) := (e.symm (y,r)).1
  have hg (x) : g (f x) = x := by
    have h := same_block e.symm hd (x := (f x,r)) (y := e (x,r)) rfl
    rw [RelIso.symm_apply_apply] at h
    exact h
  have hf (y) : f (g y) = y := by
    have h := same_block e hd (x := (g y,r)) (y := e.symm (y,r)) rfl
    rw [RelIso.apply_symm_apply] at h
    exact h
  refine ⟨⟨⟨f,g,hg,hf⟩,?_⟩⟩
  intro x y
  change H.Adj (f x) (f y) ↔ G.Adj x y
  constructor
  · intro h
    have hh : G.Adj (g (f x)) (g (f y)) :=
      projects e.symm hd (x := (f x,r)) (y := (f y,r)) h
    rwa [hg,hg] at hh
  · exact projects e hd (x := (x,r)) (y := (y,r))

end RootedBallCounts.Block
