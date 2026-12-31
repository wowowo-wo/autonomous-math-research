import DeckOne.Chart
import DeckOne.MatrixDef
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Sum

namespace DeckOne.Build
open Finset SimpleGraph Sum
open scoped Classical
noncomputable section

abbrev Vert (m r : ℕ) := Fin m ⊕ Fin (m + r)
variable {m r k : ℕ}

theorem card_vert : Fintype.card (Vert m r) = 2*m+r := by
  simp only [Vert, Fintype.card_sum, Fintype.card_fin]
  omega

def extend (r : ℕ) (x : Fin m) : Fin (m+r) := ⟨x, by omega⟩

def cross (B : Board m) (x : Fin m) (y : Fin (m+r)) : Prop :=
  y.val = x.val ∨ y.val = x.val + 1 ∨ ∃ j ∈ B x, extend r j = y

def adj (B : Board m) : Vert m r → Vert m r → Prop
  | inl x, inr y => cross B x y
  | inr y, inl x => cross B x y
  | _, _ => False

def graph (r : ℕ) (B : Board m) : SimpleGraph (Vert m r) where
  Adj := adj B
  symm := by constructor; rintro (_|_) (_|_) <;> exact id
  loopless := by constructor; rintro (_|_) <;> exact id


def idx : Vert m r → ℕ
  | inl i => i.val
  | inr i => i.val

lemma idx_inj (B : Board m) (x : Vert m r) :
    Set.InjOn idx ((graph r B).neighborSet x) := by
  rintro (a|a) ha (b|b) hb hab <;> cases x <;>
    simp only [mem_neighborSet, graph, adj, idx] at * <;> simp_all [Fin.ext_iff]

lemma degree_aux (B : Board m) (x : Vert m r) (s : Finset (Fin m))
    (hs : s.card ≤ k) (a b : ℕ)
    (h : ∀ y, (graph r B).Adj x y → idx y = a ∨ idx y = b ∨ ∃ i ∈ s, i.val = idx y) :
    (graph r B).degree x ≤ k + 2 := by
  let t := s.image Fin.val
  have H : (graph r B).degree x ≤ (insert a (insert b t)).card := by
    apply card_le_card_of_injOn idx
    · intro y hy
      simp only [Finset.mem_coe, mem_insert, t, mem_image]
      exact h y ((mem_neighborFinset ..).mp hy)
    · exact (idx_inj B x).mono (by simp)
  have ht : t.card ≤ k := card_image_le.trans hs
  have hb := card_insert_le b t
  have ha := card_insert_le a (insert b t)
  omega

lemma degree (r : ℕ) {B : Board m} (h : B ∈ balanced m k) (x : Vert m r) :
    (graph r B).degree x ≤ k + 2 := by
  obtain ⟨hrow,hcol⟩ := (mem_filter.mp h).2
  cases x with
  | inl i =>
    apply degree_aux B _ (B i) (hrow i).le i.val (i.val + 1)
    rintro (j|j) hj
    · exact False.elim hj
    rcases (show cross B i j from hj) with e | e | ⟨a,ha,rfl⟩
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr ⟨a,ha,rfl⟩)
  | inr j =>
    by_cases hj : j.val < m
    · let a : Fin m := ⟨j,hj⟩
      apply degree_aux B _ _ (hcol a).le j.val (j.val - 1)
      rintro (i|i) hi
      · rcases (show cross B i j from hi) with e | e | ⟨b,hb,he⟩
        · exact Or.inl e.symm
        · exact Or.inr (Or.inl (show i.val = j.val - 1 by omega))
        have e : b = a := Fin.ext (congrArg (@Fin.val (m+r)) he)
        subst b
        exact Or.inr (Or.inr ⟨i,mem_filter.mpr ⟨mem_univ _,hb⟩,rfl⟩)
      exact False.elim hi
    · apply degree_aux B _ ∅ (by simp) j.val (j.val - 1)
      rintro (i|i) hi
      · rcases (show cross B i j from hi) with e | e | ⟨b,hb,rfl⟩
        · exact Or.inl e.symm
        · exact Or.inr (Or.inl (show i.val = j.val - 1 by omega))
        exact (hj b.isLt).elim
      exact False.elim hi

def first (hm : 0 < m) (r : ℕ) : Vert m r := inr ⟨0,by omega⟩

/-- Following right 0, left 0, right 1, left 1, … visits every vertex. -/
lemma pathInd (hm : 0 < m) (hr : r ≤ 1) (P : Vert m r → Prop)
    (base : P (first hm r))
    (left : ∀ i, P (inr (extend r i)) → P (inl i))
    (right : ∀ i j, j.val = i.val + 1 → P (inl i) → P (inr j)) : ∀ x, P x := by
  have H (j : Fin (m+r)) : P (inr j) := by
    obtain ⟨j,hj⟩ := j
    induction j with
    | zero => exact base
    | succ j ih => exact right ⟨j, by omega⟩ _ rfl (left _ (ih (by omega)))
  rintro (i|j)
  · exact left i (H _)
  exact H j

lemma connected (hm : 0 < m) (hr : r ≤ 1) (B : Board m) : (graph r B).Connected := by
  have H : ∀ x, (graph r B).Reachable (first hm r) x := by
    apply pathInd hm hr _ Reachable.rfl
    · intro i hi
      exact hi.trans (Adj.reachable (show (graph r B).Adj (inr (extend r i)) (inl i) from Or.inl rfl))
    intro i j e hi
    exact hi.trans (Adj.reachable (show (graph r B).Adj (inl i) (inr j) from Or.inr (.inl e)))
  let _ : Nonempty (Vert m r) := ⟨first hm r⟩
  exact ⟨fun x y => (H x).symm.trans (H y)⟩

end
end DeckOne.Build
