import RootedBallCounts.UpperOwners
import RootedBallCounts.UpperEncoding

/-!
From the two incidence budgets to a graph description. The header selects
the chart graphs, numbered vertices, and short and long record readers.
-/
namespace RootedBallCounts.Encoding
open Finset Carving
noncomputable section
open scoped Classical

variable {H A B V : Type*} {C : H → Type*} {k m : ℕ}
variable (R : Readers C ℕ A B) {E : V → V → Prop} [Fintype V]

/-- Conditions imposed on the charts for a particular pair of radius lists.
The maps own and read are part of the proof and do not enter the message. -/
def available (X : V → Finset V) (us vs : List (Set V)) (E : V → V → Prop) : Prop :=
  ∃ (h : H) (links : C h → C h → Prop)
    (r : (ChartCode.mk (R.index h) (R.edge h) links).Realization E),
    (∀ x, ∃ y, R.index h (r.own x) ≠ R.index h (r.own y)) ∧
    (∀ x, R.index h (r.own x) = owner (us ++ vs) x) ∧
    (∀ x c, links (r.own x) c → (∃ u ∈ us, splitAtBall (↑(X x)) u) →
      ∃ a, R.short h a = some (r.own x, c)) ∧
    (∀ x c, links (r.own x) c → ∃ b, R.long h b = some (r.own x, c))

theorem pay [∀ h, Fintype (C h)] (X : V → Finset V) (us vs : List (Set V))
    (ball : ∀ x y, y ∈ X x ↔ x = y ∨ E x y) (cov : ∀ y, ∃ U ∈ us ++ vs, y ∈ U)
    (charts : available R X us vs E)
    (allBound : (∑ x, incidences (↑(X x)) (us ++ vs)) ≤ (k : ℝ))
    (longBound : (∑ x, longIncidences (↑(X x)) us vs) ≤ (m : ℝ)) :
    affordable R k m E := by
  obtain ⟨h, links, r, proper, labels, short, long⟩ := charts
  let nice := fun x => ∃ u ∈ us, splitAtBall (↑(X x)) u
  let row := fun x => (univ.filter (links (r.own x))).image (Prod.mk (r.own x))
  let s := fun x => if nice x then row x else ∅
  let t := fun x => if nice x then ∅ else row x
  have rowMem (x : V) (p : C h × C h) :
      p ∈ row x ↔ p.1 = r.own x ∧ links (r.own x) p.2 := by
    rcases p with ⟨a,b⟩
    simp [row, eq_comm, and_comm]
  have rowBound (x : V) :
      ((row x).card : ℝ) ≤ incidences (↑(X x)) (us ++ vs) := by
    rw [incidence_card _ _ x ((ball x x).mpr (Or.inl rfl)) (fun y _ => cov y),
      ← link_card r _ labels x _ (ball x)]
    exact Nat.cast_le.mpr card_image_le
  have cap (f : V → Finset (C h × C h)) (g : V → ℝ) (l : ℕ)
      (p : ∀ x, ((f x).card : ℝ) ≤ g x) (b : ∑ x, g x ≤ (l : ℝ)) :
      (univ.biUnion f).card ≤ l := by
    apply card_biUnion_le.trans
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_sum]
    exact (sum_le_sum fun x _ => p x).trans b
  have join : (fun a b => (a,b) ∈ univ.biUnion s ∨ (a,b) ∈ univ.biUnion t) = links := by
    funext a b
    apply propext
    constructor
    · rintro (hs | ht)
      · obtain ⟨x, _, hx⟩ := mem_biUnion.mp hs
        by_cases hn : nice x
        · rw [show s x = row x from ite_eq_left hn, rowMem] at hx
          rw [show a = r.own x from hx.1]
          exact hx.2
        · simp [s, hn] at hx
      · obtain ⟨x, _, hx⟩ := mem_biUnion.mp ht
        by_cases hn : nice x
        · simp [t, hn] at hx
        · rw [show t x = row x from ite_eq_right hn, rowMem] at hx
          rw [show a = r.own x from hx.1]
          exact hx.2
    · intro hl
      have own := ((r.links a b).mp hl).1
      have hp : (a,b) ∈ row (r.read b) := (rowMem _ _).mpr ⟨own, own ▸ hl⟩
      by_cases hn : nice (r.read b)
      · exact Or.inl (mem_biUnion.mpr ⟨r.read b, mem_univ _, by simpa [s, hn] using hp⟩)
      · exact Or.inr (mem_biUnion.mpr ⟨r.read b, mem_univ _, by simpa [t, hn] using hp⟩)
  refine ⟨h, univ.biUnion s, univ.biUnion t, cap s _ _ ?_ allBound,
    cap t _ _ ?_ longBound, ?_, ?_, ?_⟩
  · intro x
    by_cases hn : nice x
    · simpa [s, hn] using rowBound x
    · simp [s, hn, incidences]
  · intro x
    change ((t x).card : ℝ) ≤ if nice x then 0 else incidences (↑(X x)) (us ++ vs)
    by_cases hn : nice x
    · simp [t, hn]
    · simpa [t, hn] using rowBound x
  · rintro ⟨a,b⟩ hp
    obtain ⟨x, _, hx⟩ := mem_biUnion.mp hp
    by_cases hn : nice x
    · rw [show s x = row x from ite_eq_left hn, rowMem] at hx
      have eq : a = r.own x := hx.1
      rw [eq]
      exact short x b hx.2 hn
    · simp [s, hn] at hx
  · rintro ⟨a,b⟩ hp
    obtain ⟨x, _, hx⟩ := mem_biUnion.mp hp
    by_cases hn : nice x
    · simp [t, hn] at hx
    · rw [show t x = row x from ite_eq_right hn, rowMem] at hx
      have eq : a = r.own x := hx.1
      rw [eq]
      exact long x b hx.2
  · unfold dataCode
    rw [join]
    exact ⟨r, proper⟩

end
end RootedBallCounts.Encoding
