import RootedBallCounts.LowerReplacement
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum

/-! A pendant path adjusts the order without changing the original
two-core of a graph whose minimum degree is at least two. -/

namespace RootedBallCounts.Tail
open SimpleGraph Patch
open scoped Classical

variable {A B : Type} (G : SimpleGraph A) (a : A) {k : ℕ}

def edge : A ⊕ Fin k → A ⊕ Fin k → Prop
  | .inl x, .inl y => G.Adj x y
  | .inl x, .inr j => x = a ∧ j.val = 0
  | .inr i, .inl y => y = a ∧ i.val = 0
  | .inr i, .inr j => i.val+1 = j.val ∨ j.val+1 = i.val

def graft (k : ℕ) : SimpleGraph (A ⊕ Fin k) where
  Adj := edge G a
  symm := by
    constructor
    rintro (x|i) (y|j) h
    · exact (show G.Adj x y from h).symm
    · exact h
    · exact h
    · exact Or.symm h
  loopless := by
    constructor
    rintro (x|i) h
    · exact G.loopless.irrefl x h
    · simp [edge] at h

variable {G a} {H : SimpleGraph B} {b : B}

theorem connected (hc : G.Connected) (a : A) (k : ℕ) : (graft G a k).Connected := by
  have : Nonempty (A ⊕ Fin k) := ⟨.inl a⟩
  let f : G →g graft G a k := ⟨Sum.inl, fun {_ _} h => h⟩
  have reach (y : A ⊕ Fin k) : (graft G a k).Reachable (.inl a) y := by
    rcases y with x|⟨i,hi⟩
    · obtain ⟨w⟩ := hc.preconnected a x
      exact ⟨w.map f⟩
    · induction i with
      | zero =>
        have he : (graft G a k).Adj (.inl a) (.inr ⟨0,hi⟩) := ⟨rfl,rfl⟩
        exact he.reachable
      | succ i ih =>
        have he : (graft G a k).Adj (.inr ⟨i,by omega⟩) (.inr ⟨i+1,hi⟩) := Or.inl rfl
        exact (ih (by omega)).trans he.reachable
  exact ⟨fun x y => (reach x).symm.trans (reach y)⟩

theorem edit (hc : G.Connected) (a : A) (k : ℕ) : Edit G (graft G a k) a := by
  refine ⟨connected hc _ _,?_,?_⟩
  · rintro (x|i) (y|j) h
    · exact (dist_eq_one_iff_adj.mpr (show G.Adj x y from h)).le
    · change x = a ∧ _ at h
      change G.dist x a ≤ 1
      rw [h.1]; simp
    · change y = a ∧ _ at h
      change G.dist a y ≤ 1
      rw [h.1]; simp
    · exact (dist_self (G := G) (v := a)).trans_le (Nat.zero_le _)
  · intro x hx
    rintro (y|j)
    · change G.Adj x y ↔ _
      simp
    · have hn : x ≠ a := by intro e; subst x; simp at hx
      change (x = a ∧ j.val = 0) ↔ _
      simp [hn]

theorem new_adj (e : A ≃ B) (he : e a = b)
    (u v : A ⊕ Fin k)
    (ho : ∀ x y, u = .inl x → v = .inl y → (H.Adj (e x) (e y) ↔ G.Adj x y)) :
    (graft H b k).Adj (Equiv.sumCongr e (Equiv.refl _) u)
      (Equiv.sumCongr e (Equiv.refl _) v) ↔ (graft G a k).Adj u v := by
  rcases u with x|i <;> rcases v with y|j
  · exact ho _ _ rfl rfl
  · change (e x = b ∧ j.val = 0) ↔ (x = a ∧ j.val = 0)
    rw [← he,e.injective.eq_iff]
  · change (e y = b ∧ i.val = 0) ↔ (y = a ∧ i.val = 0)
    rw [← he,e.injective.eq_iff]
  · rfl

/-- For each new vertex there is at most one neighbor other than the
next vertex along the tail. -/
private theorem forward (i : Fin k) {u v : A ⊕ Fin k} (hne : u ≠ v)
    (hu : (graft G a k).Adj (.inr i) u) (hv : (graft G a k).Adj (.inr i) v) :
    ∃ j : Fin k, j.val = i.val+1 ∧ (u = .inr j ∨ v = .inr j) := by
  change edge G a _ _ at hu hv
  rcases u with x|j <;> rcases v with y|l <;> simp only [edge] at hu hv
  · exact (hne (congrArg Sum.inl (hu.1.trans hv.1.symm))).elim
  · exact ⟨l,by omega,Or.inr rfl⟩
  · exact ⟨j,by omega,Or.inl rfl⟩
  · by_cases h : j.val = i.val+1
    · exact ⟨j,h,Or.inl rfl⟩
    · have hl : j ≠ l := fun e => hne (congrArg Sum.inr e)
      exact ⟨l,by omega,Or.inr rfl⟩

def Two (G : SimpleGraph A) : Prop :=
  ∀ x, ∃ y z, G.Adj x y ∧ G.Adj x z ∧ y ≠ z

theorem preserves_old (hg : Two G) (e : graft G a k ≃g graft H b k) (x : A) :
    ∃ y, e (.inl x) = .inl y := by
  have avoid (i : Fin k) : ∀ u, e (.inl u) ≠ .inr i := by
    suffices ∀ n (j : Fin k), k - j.val = n → ∀ u, e (.inl u) ≠ .inr j from this _ i rfl
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro j hj u hu
      obtain ⟨v,w,hv,hw,hne⟩ := hg u
      have h₁ : (graft H b k).Adj (.inr j) (e (.inl v)) := hu ▸ e.map_adj_iff.mpr hv
      have h₂ : (graft H b k).Adj (.inr j) (e (.inl w)) := hu ▸ e.map_adj_iff.mpr hw
      have hn : e (.inl v) ≠ e (.inl w) := e.injective.ne (Sum.inl_injective.ne hne)
      obtain ⟨l,hl,he⟩ := forward j hn h₁ h₂
      exact he.elim (ih (k-l.val) (by omega) l rfl v) (ih (k-l.val) (by omega) l rfl w)
  cases h : e (.inl x) with
  | inl y => exact ⟨y,rfl⟩
  | inr i => exact (avoid i x h).elim

theorem recover (hg : Two G) (hh : Two H) (e : graft G a k ≃g graft H b k) :
    Nonempty (G ≃g H) := by
  choose f hf using preserves_old hg e
  choose g gh using preserves_old hh e.symm
  have lh (x) : g (f x) = x := Sum.inl_injective (α := A) (β := Fin k)
    (by rw [← gh, ← hf, RelIso.symm_apply_apply])
  have rh (y) : f (g y) = y := Sum.inl_injective (α := B) (β := Fin k)
    (by rw [← hf, ← gh, RelIso.apply_symm_apply])
  refine ⟨⟨⟨f,g,lh,rh⟩,?_⟩⟩
  intro x y
  have he := e.map_adj_iff (v := .inl x) (w := .inl y)
  rw [hf,hf] at he
  exact he

end RootedBallCounts.Tail
