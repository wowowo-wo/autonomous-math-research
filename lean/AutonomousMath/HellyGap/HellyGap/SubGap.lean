import Mathlib.Basic.Finite.Sum
import HellyGap.SubDistance
import HellyGap.ExceptionalBounds

namespace HellyGap.Subdivision

variable {V I : Type} [Finite V] {G : SimpleGraph V} {l h : ℕ}

def roundUp (l r : ℕ) := (r + l/2 + l-1)/l

theorem rounding (hl : 0 < l) (r : ℕ) :
    r+l/2 ≤ l*roundUp l r ∧ l*roundUp l r ≤ r+l/2+l-1 := by
  have := Nat.mod_add_div (r + l/2 + l-1) l
  have := Nat.mod_lt (r + l/2 + l-1) hl
  unfold roundUp
  omega

theorem project_pair (hg : G.Connected) (hl : 0 < l) {x y : Space G l}
    {p q : V} {a b : ℕ} (hx : (graph G l).dist x (old G l p) ≤ l/2)
    (hy : (graph G l).dist y (old G l q) ≤ l/2) (h : (graph G l).dist x y ≤ a+b) :
    G.dist p q ≤ roundUp l a + roundUp l b := by
  apply Nat.le_of_mul_le_mul_left _ hl
  rw [← distance hg hl, mul_add]
  rw [SimpleGraph.dist_comm] at hx
  have c := connected hg hl
  have hv := c.dist_triangle.trans (Nat.add_le_add hx
    (c.dist_triangle.trans (Nat.add_le_add h hy)))
  exact hv.trans (by have := rounding hl a; have := rounding hl b; omega)

theorem recover (hg : G.Connected) (hl : 0 < l) {x : Space G l} {p q : V} {r : ℕ}
    (hx : (graph G l).dist x (old G l p) ≤ l/2)
    (sol : G.dist p q ≤ roundUp l r + h) :
    (graph G l).dist x (old G l q) ≤ r + l*(h+2) := by
  have h₁ := Nat.mul_le_mul_left l sol
  rw [← distance hg hl,mul_add] at h₁
  refine ((connected hg hl).dist_triangle.trans (Nat.add_le_add hx h₁)).trans ?_
  have := rounding hl r
  rw [mul_add, mul_two]
  omega

theorem equal (hg : G.Connected) (hl : 0 < l) (H : EqualRadius G h) :
    EqualRadius (graph G l) (l*(h+2)) := by
  intro I x r comp
  choose p hp using fun i => dense G hl (x i)
  obtain ⟨q,hq⟩ := H p (roundUp l r) fun i j =>
    project_pair hg hl (hp i) (hp j) (comp i j)
  exact ⟨old G l q, fun i => recover hg hl (hp i) (hq i)⟩

theorem triples (hg : G.Connected) (hl : 0 < l) (H : ThreeBalls G h) :
    ThreeBalls (graph G l) (l*(h+2)) := by
  intro x y z a b c hxy hxz hyz
  obtain ⟨p,hp⟩ := dense G hl x
  obtain ⟨q,hq⟩ := dense G hl y
  obtain ⟨r,hr⟩ := dense G hl z
  obtain ⟨v,u,w,t⟩ := H p q r (roundUp l a) (roundUp l b) (roundUp l c)
    (project_pair hg hl hp hq hxy) (project_pair hg hl hp hr hxz) (project_pair hg hl hq hr hyz)
  exact ⟨old G l v, recover hg hl hp u, recover hg hl hq w, recover hg hl hr t⟩

theorem full (hg : G.Connected) (hl : 0 < l) (H : AllRadii G h) :
    AllRadii (graph G l) (l*(h+2)) := by
  intro I x r comp
  choose p hp using fun i => dense G hl (x i)
  obtain ⟨q,hq⟩ := H p (fun i => roundUp l (r i)) fun i j =>
    project_pair hg hl (hp i) (hp j) (comp i j)
  exact ⟨old G l q, fun i => recover hg hl (hp i) (hq i)⟩

theorem to_original (hg : G.Connected) (hl : 0 < l) (H : AllRadii (graph G l) h) :
    AllRadii G ((h+l/2)/l) := by
  intro I x r comp
  obtain ⟨y,hy⟩ := H (fun i => old G l (x i)) (fun i => l*r i) fun i j => by
    rw [distance hg hl,← mul_add]
    exact Nat.mul_le_mul_left _ (comp i j)
  obtain ⟨q,hq⟩ := dense G hl y
  refine ⟨q, fun i => ?_⟩
  have a := (connected hg hl).dist_triangle.trans (Nat.add_le_add (hy i) hq)
  rw [distance hg hl] at a
  suffices G.dist (x i) q - r i ≤ (h+l/2)/l by omega
  rw [Nat.le_div_iff_mul_le hl,mul_comm,Nat.mul_sub]
  omega

theorem estimates (hg : G.Connected) (hl : 0 < l) :
    l*hellyGap G ≤ hellyGap (graph G l) + l/2 ∧
    hellyGap (graph G l) ≤ l*(hellyGap G+2) := by
  refine ⟨?_, hellyGap_le (full hg hl (hellyGap_spec hg))⟩
  rw [mul_comm, ← Nat.le_div_iff_mul_le hl]
  exact hellyGap_le (to_original hg hl (hellyGap_spec (connected hg hl)))

end HellyGap.Subdivision
