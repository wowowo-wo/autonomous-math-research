import RootedBallCounts.Schedules
import RootedBallCounts.UpperReaders

namespace RootedBallCounts
namespace Distances
open Finset Carving Encoding
noncomputable section
open scoped Classical

variable {D : Type} {W : D → Type} [∀ d, Fintype (W d)]
variable {V : Type} [Fintype V] {G : Distances V} {s q n : ℕ}
variable (H : ∀ d, Distances (W d))

/-- Common chart-dependent data for every realization of the list. -/
structure Atlas (s q : ℕ) where
  allow : (Fin q → D) → Finset ℕ
  range : ∀ a, allow a ⊆ Icc (150*s) (300*s)
  many : ∀ a, s ≤ (allow a).card
  pos : ∀ h : Header D q s, ∀ j : Fin q, Finset (W (h.1 j))
  cap : ∀ h j, (pos h j).card ≤ q^7
  test : ∀ (h : Header D q s) (j : Fin q) {V : Type} [Fintype V] {G : Distances V} (C : Chart G (H (h.1 j)) s)
    {p : V} (m : G.Hub s p) {z : W (h.1 j)} {r : ℕ},
    r ∈ allow h.1 → (∃ l, (h.2 l).val = r) → (H (h.1 j)).d C.root z ≤ 381*s →
    (m.dist (C.i z) = r ∨ m.dist (C.i z) = r+1) → z ∈ pos h j

theorem atlas (geo : ∀ d, (H d).Geodesic) (size : ∀ d, Fintype.card (W d) ≤ n)
    (hs : 10^7 ≤ s) (hq : budget n s ≤ q) : Nonempty (Atlas H s q) := by
  have per (a : Fin q → D) := boundaries (fun j => H (a j)) (fun j => geo (a j))
    n s q hs hq (by simp) (fun j => size (a j))
  choose A rng many test using per
  let B (h : Header D q s) := (univ.image (fun l => (h.2 l).val)) ∩ A h.1
  have few (h : Header D q s) : (B h).card ≤ q :=
    (card_le_card inter_subset_left).trans (card_image_le.trans (by simp))
  choose P cap hits using fun (h : Header D q s) =>
    test h.1 (B h) inter_subset_right (few h)
  refine ⟨⟨A,rng,fun a => by have := many a; omega,P,cap,?_⟩⟩
  intro h j V inst G C p m z r hr ex hz near
  obtain ⟨l,e⟩ := ex
  exact hits h j C m (mem_inter.mpr ⟨mem_image.mpr ⟨l,mem_univ _,e⟩,hr⟩) hz near

/-- Chart witnesses for a graph at a given list entry. -/
structure Observation (G : Distances V) (s : ℕ) (p : V) where
  d : D
  chart : Chart G (H d) s
  root : chart.i chart.root = p
  inj : Function.Injective chart.i
  edge : ∀ x y, (H d).d x y = 1 ↔ G.d (chart.i x) (chart.i y) = 1

variable {H}

def selected (P : G.Plan s) (base : V) (q : ℕ) (j : Fin q) : V :=
  ((P.a ++ P.b)[j.val]?).getD base

def types (P : G.Plan s) (base : V) (q : ℕ) (O : ∀ p, Observation H G s p) :=
  fun j => (O (selected P base q j)).d

theorem padded (R : Finset ℕ) (rng : R ⊆ Icc (150*s) (300*s)) (many : s ≤ R.card)
    (is : List ℕ) (le : is.length ≤ q) (legal : ∀ j ∈ is, j < s) :
    ∃ f : Fin q → Fin (300*s+1), ∀ j ∈ is, ∃ i, (f i).val = radii R j := by
  let f (i : Fin q) : Fin (300*s+1) :=
    if h : i.val < is.length then
      ⟨radii R is[i.val], Nat.lt_succ_of_le
        (mem_Icc.mp (rng (radii_mem (lt_of_lt_of_le
          (legal is[i.val] (List.getElem_mem _)) many)))).2⟩
    else ⟨0,Nat.zero_lt_succ _⟩
  refine ⟨f,?_⟩
  intro j hj
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hj
  exact ⟨⟨i,lt_of_lt_of_le hi le⟩,by simp [f,hi]⟩

theorem center_index (P : G.Plan s) (base : V) (hq : 2*budget (Fintype.card V) s ≤ q)
    (R : Finset ℕ) (rng : R ⊆ Icc (150*s) (300*s)) (many : s ≤ R.card)
    (is js : List ℕ) (le : is.length = (P.early many).length) (ll : js.length = P.late.length)
    (valid : ∀ i ∈ is, i < s) (valid' : ∀ j ∈ js, j < s+1) (x : V) :
    ∃ j : Fin q, j.val = owner (cuts (P.early many) is ++ cuts P.late js) x ∧
      G.d (selected P base q j) x ≤ 380*s := by
  obtain ⟨p,hp,d⟩ := P.close many rng le ll valid valid' x
  generalize owner _ x = i at hp ⊢
  have h := (List.getElem?_eq_some_iff.mp hp).choose
  rw [List.length_append] at h
  have a := P.lenA
  have b := P.lenB
  exact ⟨⟨i,by omega⟩,rfl,by simpa [selected,hp] using d⟩

end
end Distances
end RootedBallCounts
