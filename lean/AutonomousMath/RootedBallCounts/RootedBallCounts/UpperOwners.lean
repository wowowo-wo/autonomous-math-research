import RootedBallCounts.UpperPartition
import RootedBallCounts.UpperRecovery

/-!
Identify the numerical incidence count with the number of other parts met
by the closed neighborhood, then with the number of links in the chart code.
-/
namespace RootedBallCounts.Carving
open Finset
noncomputable section
open scoped Classical
variable {V C : Type*}

/-- Index of the first covering neighborhood, or the list length if uncovered. -/
def owner : List (Set V) → V → ℕ
  | [], _ => 0
  | U :: us, x => if x ∈ U then 0 else (owner us x).succ

theorem owner_mem {x : V} {us : List (Set V)} (hx : ∃ U ∈ us, x ∈ U) :
    ∃ U, us[owner us x]? = some U ∧ x ∈ U := by
  induction us with
  | nil => simp at hx
  | cons U us ih =>
    by_cases h : x ∈ U
    · exact ⟨U, by simp [owner, h], h⟩
    obtain ⟨W, hw, hx⟩ := hx
    have hw' := (List.mem_cons.mp hw).resolve_left (fun eq => h (eq ▸ hx))
    obtain ⟨W, he, hm⟩ := ih ⟨_, hw', hx⟩
    exact ⟨W, by simpa [owner, h] using he, hm⟩

theorem visits_card (X : Finset V) (us : List (Set V))
    (cov : ∀ x ∈ X, ∃ U ∈ us, x ∈ U) :
    visits (↑X) us = ((X.image (owner us)).card : ℝ) := by
  induction us generalizing X with
  | nil =>
    have hx : X = ∅ := eq_empty_of_forall_notMem fun x h => by simpa using cov x h
    simp [hx, visits]
  | cons U us ih =>
    let Y := X.filter (fun x => x ∉ U)
    have eq : (↑X : Set V) \ U = ↑Y := by ext y; simp [Y]
    have cov' : ∀ x ∈ Y, ∃ W ∈ us, x ∈ W := by
      intro x hx
      obtain ⟨hx, hn⟩ := mem_filter.mp hx
      obtain ⟨W, hw, hm⟩ := cov x hx
      exact ⟨W, (List.mem_cons.mp hw).resolve_left fun e => hn (e ▸ hm), hm⟩
    let A := (Y.image (owner us)).image Nat.succ
    have zero : 0 ∉ A := by simp [A]
    have card : A.card = (Y.image (owner us)).card :=
      card_image_of_injective _ Nat.succ_injective
    have mem (i : ℕ) : i ∈ X.image (owner (U :: us)) ↔
        (i = 0 ∧ (↑X ∩ U : Set V).Nonempty) ∨ i ∈ A := by
      constructor
      · intro hi
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
        by_cases hu : x ∈ U
        · exact Or.inl ⟨by simp [owner, hu], x, hx, hu⟩
        exact Or.inr (mem_image.mpr ⟨_, mem_image_of_mem (owner us) (mem_filter.mpr ⟨hx, hu⟩),
          by simp [owner, hu]⟩)
      · rintro (⟨rfl, x, hx, hu⟩ | hi)
        · exact mem_image.mpr ⟨x, hx, by simp [owner, hu]⟩
        obtain ⟨m, hm, rfl⟩ := mem_image.mp hi
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hm
        obtain ⟨hx, hu⟩ := mem_filter.mp hx
        exact mem_image.mpr ⟨x, hx, by simp [owner, hu]⟩
    rw [visits, eq, ih Y cov']
    by_cases meet : (↑X ∩ U : Set V).Nonempty
    · have he : X.image (owner (U :: us)) = insert 0 A := by
        ext i
        simp only [mem, meet, and_true, mem_insert]
      rw [ite_eq_left meet, he, card_insert_of_notMem zero, card, Nat.cast_add, Nat.cast_one,
        add_comm]
    · have he : X.image (owner (U :: us)) = A := by
        ext i
        simp only [mem, meet, and_false, false_or]
      rw [ite_eq_right meet, zero_add, he, card]

def targets (X : Finset V) (us : List (Set V)) (x : V) :=
  (X.image (owner us)).erase (owner us x)

theorem incidence_card (X : Finset V) (us : List (Set V)) (x : V) (hx : x ∈ X)
    (cov : ∀ y ∈ X, ∃ U ∈ us, y ∈ U) :
    incidences (↑X) us = ((targets X us x).card : ℝ) := by
  have ce : (targets X us x).card + 1 = (X.image (owner us)).card :=
    card_erase_add_one (mem_image_of_mem _ hx)
  rw [incidences, visits_card X us cov, ← ce, Nat.cast_add, Nat.cast_one,
    add_sub_cancel_right, max_eq_right (Nat.cast_nonneg _)]

/-- Each destination part corresponds to exactly one linked position. -/
theorem link_card [Fintype C] {d : ChartCode C ℕ} {E : V → V → Prop}
    (r : d.Realization E) (us : List (Set V)) (labels : ∀ x, d.index (r.own x) = owner us x)
    (x : V) (X : Finset V) (ball : ∀ y, y ∈ X ↔ x = y ∨ E x y) :
    (univ.filter fun c => d.link (r.own x) c).card = (targets X us x).card := by
  apply card_bij (fun c _ => d.index c)
  · intro c hc
    obtain ⟨own, diff, y, hy, e⟩ := (r.links _ _).mp (mem_filter.mp hc).2
    have eq := congrArg r.read own
    rw [r.read_own, r.read_own] at eq
    rw [← eq] at e
    exact mem_erase.mpr ⟨by rw [← labels]; exact Ne.symm diff,
      mem_image.mpr ⟨y, (ball _).mpr (Or.inr e), (labels _).symm.trans hy⟩⟩
  · intro a ha b hb same
    have h1 := ((r.links _ _).mp (mem_filter.mp ha).2).1
    have h2 := ((r.links _ _).mp (mem_filter.mp hb).2).1
    have eq := congrArg r.read (h1.symm.trans h2)
    rw [r.read_own, r.read_own] at eq
    exact r.unique _ _ same eq
  · intro i hi
    obtain ⟨ne, hm⟩ := mem_erase.mp hi
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hm
    have e := ((ball _).mp hy).resolve_left fun eq => ne (congrArg _ eq.symm)
    obtain ⟨c, idx, val⟩ := r.covers _ _ e
    refine ⟨c, mem_filter.mpr ⟨mem_univ _, (r.links _ _).mpr ?_⟩, idx.trans (labels y)⟩
    rw [val, idx, labels, labels]
    exact ⟨rfl, Ne.symm ne, y, labels _, e⟩

end
end RootedBallCounts.Carving
