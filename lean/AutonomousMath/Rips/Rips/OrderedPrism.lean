import Rips.Prism
import Mathlib.Order.Prod.Lex.Basic

namespace Rips.Lower

@[instance_reducible]
def lexOrder (X Y : Type) [LinearOrder X] [LinearOrder Y] : LinearOrder (X × Y) :=
  LinearOrder.lift' (fun p : X × Y => toLex p) toLex.injective

variable {X Y K : Type} [LinearOrder X] [LinearOrder Y] [Field K]
local instance (priority := 2000) prodLT : LT (X × Y) := (lexOrder X Y).toLT

theorem lexOrder_lt (x y : X × Y) :
    x < y ↔ x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 < y.2 :=
  Prod.Lex.toLex_lt_toLex (x := x) (y := y)

theorem ordered_prism_support (a b : X) (f : List (X × Y) → K) (l : List Y)
    (hlt : a < b) (hs : l.Pairwise (· < ·))
    (h : ∀ t, t.length = l.length+1 →
      (∀ p ∈ t, (p.1 = a ∨ p.1 = b) ∧ p.2 ∈ l) →
      t.Pairwise (· < ·) → f t = 0) : prism a b f l = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨lt,ord⟩ := List.pairwise_cons.mp hs
    rw [prism]
    have head : f ((a,y)::(b,y)::ys.map (Prod.mk b)) = 0 := by
      apply h _ (by simp)
      · intro p hp
        rcases List.mem_cons.mp hp with rfl|hp
        · simp
        rcases List.mem_cons.mp hp with rfl|hp
        · simp
        obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hp
        exact ⟨Or.inr rfl,List.mem_cons_of_mem _ hz⟩
      · apply List.pairwise_cons.mpr
        change (∀ p ∈ (y::ys).map (Prod.mk b), (a,y) < p) ∧
          ((y::ys).map (Prod.mk b)).Pairwise (· < ·)
        constructor
        · intro p hp
          obtain ⟨z,_,rfl⟩ := List.mem_map.mp hp
          exact (lexOrder_lt _ _).mpr (.inl hlt)
        · apply List.pairwise_map.mpr
          exact hs.imp fun {u v} e => (lexOrder_lt (b,u) (b,v)).mpr (.inr ⟨rfl,e⟩)
    rw [head,ih (fun t => f ((a,y)::t)) ord,sub_zero]
    intro t ht e st
    apply h _ (by simp [ht])
    · intro p hp
      rcases List.mem_cons.mp hp with rfl|hp
      · simp
      exact ⟨(e p hp).1,List.mem_cons_of_mem _ (e p hp).2⟩
    · refine List.pairwise_cons.mpr ⟨?_,st⟩
      intro p hp
      apply (lexOrder_lt _ _).mpr
      rcases (e p hp).1 with eq|eq
      · exact Or.inr ⟨eq.symm,lt _ (e p hp).2⟩
      · exact Or.inl (eq.symm ▸ hlt)

theorem ordered_prism_zero [MetricSpace X] [MetricSpace Y] (a b : X)
    (f : List (X × Y) → K) (l : List Y)
    (hab : dist a b ≤ 1) (hlt : a < b) (hl : small 1 l) (hs : l.Pairwise (· < ·))
    (h : ∀ t, t.length = l.length+1 → small 1 t → t.Pairwise (· < ·) → f t = 0) :
    prism a b f l = 0 := by
  apply ordered_prism_support a b f l hlt hs
  intro t ht e st
  apply h t ht _ st
  intro x hx y hy
  rw [Prod.dist_eq]
  refine max_le ?_ (hl _ (e x hx).2 _ (e y hy).2)
  rcases (e x hx).1 with ex|ex <;> rcases (e y hy).1 with ey|ey <;>
    simp [ex,ey,hab,dist_comm b a]

end Rips.Lower
