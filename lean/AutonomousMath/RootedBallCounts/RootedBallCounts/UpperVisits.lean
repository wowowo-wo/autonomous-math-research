import RootedBallCounts.UpperCuts

/-!
An interface between ordered neighborhoods and the deterministic carving bound.
Splitting a unit ball at its first meeting with each successive neighborhood
counts the distinct parts that it meets, independently of the degree.
-/
namespace RootedBallCounts.Carving
open Finset
noncomputable section
open scoped Classical
variable {V : Type*} {h : ℕ}

/-- A sorted list of integer radii with arbitrary gaps. -/
structure Schedule (V : Type*) (h : ℕ) where
  d : V → ℕ
  rad : ℕ → ℕ
  increasing : ∀ i, i + 1 < h → rad i < rad (i + 1)

namespace Schedule
variable (a : Schedule V h)

def hood (j : ℕ) : Set V := {y | a.d y ≤ a.rad j}

def threshold (B : Set V) : ℕ :=
  Nat.find (show ∃ i, i = h ∨ B ⊆ a.hood i from ⟨h, Or.inl rfl⟩)

theorem threshold_le (B : Set V) : a.threshold B ≤ h := by
  unfold threshold
  exact Nat.find_min' _ (Or.inl rfl)

theorem contains {B : Set V} {j : ℕ} (hj : j < h) (le : a.threshold B ≤ j) :
    B ⊆ a.hood j := by
  have first : a.threshold B = h ∨ B ⊆ a.hood (a.threshold B) :=
    Nat.find_spec (show ∃ i, i = h ∨ B ⊆ a.hood i from ⟨h, Or.inl rfl⟩)
  have sub := first.resolve_left (Nat.ne_of_lt (lt_of_le_of_lt le hj))
  induction j, le using Nat.le_induction with
  | base => exact sub
  | succ i _ ih =>
    intro y hy
    exact le_trans (ih (by omega) hy) (a.increasing i hj).le

/-- Two more steps in the retained list suffice after a first intersection. -/
theorem meets {B : Set V} {j : ℕ}
    (osc : ∀ y ∈ B, ∀ z ∈ B, a.d z ≤ a.d y + 2)
    (meet : (B ∩ a.hood j).Nonempty) : a.threshold B - 2 ≤ j := by
  by_cases hj : j + 2 < h
  · obtain ⟨y, hy, dy⟩ := meet
    change a.d y ≤ a.rad j at dy
    have sub : B ⊆ a.hood (j+2) := by
      intro z hz
      change a.d z ≤ a.rad (j+1+1)
      have := osc y hy z hz
      have := a.increasing (j+1) hj
      have := a.increasing j (by omega)
      omega
    have le : a.threshold B ≤ j+2 := by
      unfold threshold
      exact Nat.find_min' _ (Or.inr sub)
    omega
  · have := a.threshold_le B
    omega

end Schedule

/-- At each step remove all assigned vertices before inspecting the tail. -/
def visits (X : Set V) : List (Set V) → ℝ
  | [] => 0
  | U :: us => (if (X ∩ U).Nonempty then 1 else 0) + visits (X \ U) us

theorem empty_visits (us : List (Set V)) : visits ∅ us = 0 := by
  induction us with
  | nil => rfl
  | cons _ _ ih => simp [visits, ih]

def bill (x : V) : List (V → ℕ) → List ℕ → ℝ
  | k :: ks, j :: js => charge (k x) j + if j < k x then bill x ks js else 0
  | _, _ => 0

theorem Run.total {S : Finset V} {ks js c} (run : Run h S ks js c) :
    ∑ x ∈ S, bill x ks js = c := by
  induction run with
  | nil => simp [bill]
  | cons _ _ ih =>
    rw [← ih, rest, sum_filter]
    simp only [bill, sum_add_distrib, cost]

def cuts (as : List (Schedule V h)) (js : List ℕ) : List (Set V) :=
  List.zipWith (fun a j => a.hood j) as js

def levels (B : V → Set V) (as : List (Schedule V h)) : List (V → ℕ) :=
  as.map fun a x => a.threshold (B x)

theorem visit_bound (B : V → Set V) (as : List (Schedule V h)) (x : V)
    (osc : ∀ a ∈ as, ∀ y ∈ B x, ∀ z ∈ B x, a.d z ≤ a.d y + 2)
    (js : List ℕ) (legal : ∀ j ∈ js, j < h) (X : Set V) (sub : X ⊆ B x)
    (us : List (Set V)) (extra : ℝ)
    (tail : ∀ Y ⊆ B x, visits Y us ≤ 1 + extra) (pos : 0 ≤ extra) :
    visits X (cuts as js ++ us) ≤ 1 + bill x (levels B as) js + extra := by
  induction as generalizing js X with
  | nil => simpa [cuts, bill, levels] using tail X sub
  | cons a as ih =>
    cases js with
    | nil => simpa [cuts, bill, levels] using tail X sub
    | cons j js =>
      have hj := legal j (by simp)
      have recu := ih (fun b hb => osc b (List.mem_cons_of_mem _ hb)) js
        (fun i hi => legal i (List.mem_cons_of_mem _ hi)) (X \ a.hood j)
        (fun _ hy => sub hy.1)
      change visits X (a.hood j :: (cuts as js ++ us)) ≤
        1 + bill x ((fun y => a.threshold (B y)) :: levels B as) (j :: js) + extra
      rw [visits, bill]
      by_cases hfull : a.threshold (B x) ≤ j
      · have eq : X \ a.hood j = ∅ :=
          Set.sdiff_eq_empty.mpr (Set.Subset.trans sub (a.contains hj hfull))
        rw [eq, empty_visits, ite_eq_right (Nat.not_lt_of_ge hfull)]
        have hle : a.threshold (B x) - 2 ≤ j := by omega
        simp only [charge, hit, ite_eq_left hfull, ite_eq_left hle]
        split <;> linarith
      · rw [ite_eq_left (Nat.lt_of_not_ge hfull)]
        simp only [charge, hit, ite_eq_right hfull]
        by_cases hm : (X ∩ a.hood j).Nonempty
        · obtain ⟨y, hy, hy'⟩ := hm
          have hle := a.meets (osc a (by simp)) (j := j) ⟨y, sub hy, hy'⟩
          rw [ite_eq_left (show (X ∩ a.hood j).Nonempty from ⟨y, hy, hy'⟩), ite_eq_left hle]
          linarith
        · rw [ite_eq_right hm]
          split <;> linarith

end
end RootedBallCounts.Carving
