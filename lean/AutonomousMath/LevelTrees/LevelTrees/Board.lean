import LevelTrees.Edges

/-! # A matching and witnesses to the costs of serving it -/

namespace LevelTrees
open Finset
open scoped Classical
noncomputable section
variable {V E U J : Type} [Fintype J] {H D : ℝ} {B h : ℕ}
  (N : Net V E) (e : E) (A : Device U J H D B h)

def send {W : Type} (f : V → W) (p : V × V × ℝ) := (f p.1, f p.2.1, p.2.2)

theorem bill_map {W : Type} (f : V → W) (s : List (V × V × ℝ)) :
    bill (s.map (send f)) = bill s := by simp [bill, Function.comp_def,send]

theorem bill_add (s t : List (V × V × ℝ)) : bill (s ++ t) = bill s + bill t := by
  simp [bill]

variable [Fintype E]

structure Board (V E : Type) [Fintype E] where
  N : Net V E
  m : V → V
  rev : ∀ x, m (m x) = x
  ne : ∀ x, x ≠ m x
  eq : ∀ x, N.cheap x (m x) = N.full x (m x)
  act : Finset E
  marks : Finset E
  rest : List (V × V × ℝ)
  mate : ∀ i ∈ act, m (N.l i) = N.r i
  inc : act ⊆ marks
  used : ∀ i ∈ marks, ∃ x, N.c i x ≠ N.c i (m x)
  valid : ∀ p ∈ rest, N.cheap p.1 p.2.1 ≤ p.2.2
  cover : ∀ g, Flat N act rest g → ∀ x, g x = g (m x)

namespace Board

variable (P : Board V E)

def lower : ℝ := ∑ i ∈ P.marks, P.N.w i
def upper : ℝ := bill P.rest + ∑ i ∈ P.act, P.N.w i
def label (x : V) : ℝ := P.N.full x (P.m x)

def both := Sum.map P.m A.mate

def receipts :=
  P.rest.map (send (Sum.inl : V → V ⊕ U)) ++ A.rest.map (send (P.N.plug e))

variable (he : P.N.w e = H) (ha : e ∈ P.act)
theorem fresh (x : U) : (P.N.splice e A he).full (.inr x) (.inr (A.mate x)) = D ∧
    (P.N.splice e A he).cheap (.inr x) (.inr (A.mate x)) = D := by
  let M := P.N.splice e A he
  obtain ⟨i,hi,l⟩ := A.linked x
  have ch := M.cheap_edge (.inr i)
  have fu := M.full_edge (.inr i)
  change M.cheap (P.N.plug e (A.N.l i)) (P.N.plug e (A.N.r i)) = A.N.w i at ch
  change M.full (P.N.plug e (A.N.l i)) (P.N.plug e (A.N.r i)) = A.N.w i at fu
  rcases l with ⟨hl,hr⟩|⟨hr,hl⟩ <;> rw [hl,hr,hi] at ch fu
  · exact ⟨fu,ch⟩
  · exact ⟨(M.full_symm _ _).trans fu,(M.cheap_symm _ _).trans ch⟩

theorem receipts_valid : ∀ p ∈ P.receipts e A,
    (P.N.splice e A he).cheap p.1 p.2.1 ≤ p.2.2 := by
  let M := P.N.splice e A he
  intro p hp
  rcases List.mem_append.mp hp with h|h <;> obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
  · exact (P.N.cheap_old e A he q.1 q.2.1).trans_le (P.valid q hq)
  · rcases A.valid q hq with hx|⟨i,rfl⟩
    · exact M.cheap_extra (.inr ⟨_,_,hx,rfl,rfl⟩)
    · exact (M.cheap_edge (.inr i)).le

theorem combined_cover (g : V ⊕ U → Bool)
    (flat : Flat (P.N.splice e A he) (spliceSet e P.act A.act) (P.receipts e A) g) :
    ∀ x, g x = g (P.both A x) := by
  have h := A.cover (fun x => g (P.N.plug e x)) (by
    constructor
    · intro i hi
      exact flat.1 (.inr i) (right_set.mpr hi)
    · intro p hp
      exact flat.2 _ (List.mem_append_right _ (List.mem_map_of_mem hp)))
  have old := P.cover (fun x => g (.inl x)) (by
    constructor
    · intro i hi
      by_cases hh : i = e
      · subst i
        exact h.1
      exact flat.1 (.inl ⟨i,hh⟩) (left_set.mpr hi)
    · intro p hp
      exact flat.2 _ (List.mem_append_left _ (List.mem_map_of_mem hp)))
  rintro (x|y)
  · exact old x
  · exact h.2 y

def step (he : P.N.w e = H) (ha : e ∈ P.act) :
    Board (V ⊕ U) (Remaining e ⊕ J) where
  N := P.N.splice e A he
  m := P.both A
  rev x := by cases x <;> simp [both,P.rev,A.rev]
  ne := by
    rintro (x|y)
    · exact fun h => P.ne x (Sum.inl.inj h)
    · intro hy
      have t := (P.fresh e A he y).1
      rw [show Sum.inr (A.mate y) = (Sum.inr y : V ⊕ U) from hy.symm,Net.full_diag] at t
      obtain ⟨i,hi,_⟩ := A.linked y
      exact (A.N.pos i).ne (t.trans hi.symm)

  eq := by
    rintro (x|y)
    · exact (P.N.cheap_old e A he x (P.m x)).trans
        ((P.eq x).trans (P.N.full_old e A he x (P.m x)).symm)
    · exact (P.fresh e A he y).2.trans (P.fresh e A he y).1.symm
  act := spliceSet e P.act A.act
  marks := spliceSet e P.marks (A.direct ∪ A.act)
  rest := P.receipts e A
  mate := by
    rintro (i|j) hi
    · exact congrArg Sum.inl (P.mate i (left_set.mp hi))
    · obtain ⟨x,l,r⟩ := (A.active j (right_set.mp hi)).2
      change P.both A (P.N.plug e (A.N.l j)) = P.N.plug e (A.N.r j)
      rw [l,r]
      rfl
  inc := by
    rintro (i|j) hi
    · exact left_set.mpr (P.inc (left_set.mp hi))
    · exact right_set.mpr (mem_union_right _ (right_set.mp hi))
  used := by
    rintro (i|j) hi
    · obtain ⟨x,hx⟩ := P.used i (left_set.mp hi)
      exact ⟨.inl x,hx⟩
    · rcases mem_union.mp (right_set.mp hi) with hj|hj
      · refine ⟨.inl (P.N.l e),?_⟩
        change A.N.c j (.inr (P.N.side e (P.N.l e))) ≠
          A.N.c j (.inr (P.N.side e (P.m (P.N.l e))))
        rw [P.mate e ha,Net.left_side,Net.right_side]
        exact (mem_filter.mp hj).2
      · obtain ⟨x,l,r⟩ := (A.active j hj).2
        have hne := A.N.basis_ne j
        rw [l,r] at hne
        exact ⟨.inr x,hne⟩
  valid := P.receipts_valid e A he
  cover := P.combined_cover e A he

end Board

end
end LevelTrees
