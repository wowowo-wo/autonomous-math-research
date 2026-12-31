import RootedBallCounts.UpperCount
import RootedBallCounts.Chart
import Mathlib.Data.Fintype.Sigma

/-! Concrete chart readers. The two padded arrays in the header give the
chart types and the radii of the first family of centers. -/
namespace RootedBallCounts.Encoding
open Finset Carving
noncomputable section
open scoped Classical

abbrev Header (D : Type*) (q s : ℕ) :=
  (Fin q → D) × (Fin q → Fin (300*s+1))

variable {D : Type*} {q s n : ℕ} {V : Type*}

abbrev Positions (W : D → Type*) {q s : ℕ} (h : Header D q s) := Σ j : Fin q, W (h.1 j)

abbrev Letter (q n : ℕ) := (Fin q × Fin n) × (Fin q × Fin n)

variable {W : D → Type*} [∀ d, Fintype (W d)]

def lookup (h : Header D q s) (A : ∀ j, Finset (W (h.1 j))) (a : Fin q × Fin n) :
    Option (Positions W h) :=
  let S := A a.1
  if hl : a.2.val < S.card then some ⟨a.1, (S.equivFin.symm ⟨a.2.val, hl⟩).val⟩ else none

def pair (h : Header D q s) (A : ∀ j, Finset (W (h.1 j))) (l : Letter q n) :
    Option (Positions W h × Positions W h) := do
  let x ← lookup h A l.1
  let y ← lookup h A l.2
  return (x,y)

omit [∀ d, Fintype (W d)] in
theorem lookup_hit (h : Header D q s) (A : ∀ j, Finset (W (h.1 j))) (cap : ∀ d, (A d).card ≤ n)
    (x : Positions W h) (hx : x.2 ∈ A x.1) :
    ∃ a : Fin q × Fin n, lookup h A a = some x := by
  rcases x with ⟨j,z⟩
  let S := A j
  let i := S.equivFin ⟨z,hx⟩
  refine ⟨(j, i.castLE (cap _)), ?_⟩
  change (if hl : i.val < S.card then some (⟨j, (S.equivFin.symm ⟨i.val, hl⟩).val⟩ :
    Positions W h) else none) = _
  rw [dite_eq_left i.isLt]
  simp [i]

omit [∀ d, Fintype (W d)] in
theorem pair_hit (h : Header D q s) (A : ∀ j, Finset (W (h.1 j))) (cap : ∀ d, (A d).card ≤ n)
    (x y : Positions W h) (hx : x.2 ∈ A x.1) (hy : y.2 ∈ A y.1) :
    ∃ l : Letter q n, pair h A l = some (x,y) := by
  obtain ⟨a, ha⟩ := lookup_hit h A cap x hx
  obtain ⟨b, hb⟩ := lookup_hit h A cap y hy
  exact ⟨(a,b), by simp [pair, ha, hb]⟩

variable (H : ∀ d, Distances (W d))
  (P : ∀ h : Header D q s, ∀ j, Finset (W (h.1 j)))

def readers (n : ℕ) : Readers (Positions W (q := q) (s := s)) ℕ (Letter q (q^7)) (Letter q n) where
  index _ c := c.1.val
  edge h a b := ∃ j : Fin q, ∃ y z : W (h.1 j),
    a = ⟨j,y⟩ ∧ b = ⟨j,z⟩ ∧ (H (h.1 j)).d y z = 1
  short h := pair h (P h)
  long h := pair h (fun _ => univ)

variable {G : Distances V} {E : V → V → Prop}

theorem concrete (size : ∀ d, Fintype.card (W d) ≤ n) (cap : ∀ a d, (P a d).card ≤ q^7)
    (X : V → Finset V) (us vs : List (Set V))
    (h : Header D q s) (F : ∀ j : Fin q, Distances.Chart G (H (h.1 j)) s)
    (inj : ∀ j, Function.Injective (F j).i)
    (induced : ∀ j y z, (H (h.1 j)).d y z = 1 ↔ E ((F j).i y) ((F j).i z))
    (unit : ∀ x y, E x y → G.d x y = 1) (hs : 1 ≤ s)
    (proper : ∀ x, ∃ y, owner (us ++ vs) x ≠ owner (us ++ vs) y)
    (close : ∀ x, ∃ j : Fin q, j.val = owner (us ++ vs) x ∧ G.d ((F j).i (F j).root) x ≤ 380*s)
    (test : ∀ j z, (H (h.1 j)).d (F j).root z ≤ 381*s →
      (∃ u ∈ us, splitAtBall (↑(X ((F j).i z))) u) → z ∈ P h j) :
    available (readers H P n) X us vs E := by
  let R := readers H P n
  let read : Positions W h → V := fun c => (F c.1).i c.2
  let idx : Positions W h → ℕ := fun c => c.1.val
  let dist : Positions W h → ℕ := fun c => (H (h.1 c.1)).d (F c.1).root c.2
  have find (x : V) : ∃ c : Positions W h, idx c = owner (us ++ vs) x ∧
      read c = x ∧ dist c ≤ 380*s := by
    obtain ⟨j,lab,near⟩ := close x
    obtain ⟨z,eq,metric⟩ := (F j).lift (F j).root x (by rw [(H _).self]; omega)
    exact ⟨⟨j,z⟩,lab,eq,metric.symm.le.trans near⟩
  choose own labs val small using find
  have unique (a b : Positions W h) (ij : idx a = idx b) (same : read a = read b) : a = b := by
    rcases a with ⟨i,y⟩
    rcases b with ⟨j,z⟩
    have he : i = j := Fin.ext ij
    subst j
    exact congrArg (fun w => (⟨i,w⟩ : Positions W h)) (inj i same)
  have edges (a b : Positions W h) :
      R.edge h a b ↔ idx a = idx b ∧ E (read a) (read b) := by
    constructor
    · rintro ⟨j,y,z,rfl,rfl,adj⟩
      exact ⟨rfl, (induced j y z).mp adj⟩
    · rcases a with ⟨i,y⟩
      rcases b with ⟨j,z⟩
      rintro ⟨ij,adj⟩
      have he : i = j := Fin.ext ij
      subst j
      exact ⟨i,y,z,rfl,rfl,(induced i y z).mpr adj⟩
  have cover (x y : V) (e : E x y) :
      ∃ c, idx c = idx (own y) ∧ read c = x ∧ dist c ≤ 381*s := by
    have d : G.d (read (own y)) x = 1 := by rw [val, G.symm]; exact unit x y e
    have dy := small y
    unfold dist at dy
    unfold read at d
    obtain ⟨z,eq,metric⟩ := (F (own y).1).lift (own y).2 x (by omega)
    have tri := (H (h.1 (own y).1)).tri (F (own y).1).root (own y).2 z
    exact ⟨⟨(own y).1,z⟩,rfl,eq,le_trans tri (by omega)⟩
  let link := fun a c => a = own (read c) ∧ idx a ≠ idx c ∧
    ∃ y, idx (own y) = idx c ∧ E (read c) y
  let rep : (ChartCode.mk (R.index h) (R.edge h) link).Realization E :=
    ⟨read, own, val, unique, edges, fun x y e => by
      obtain ⟨c,lab,eq,_⟩ := cover x y e
      exact ⟨c,lab,eq⟩, fun _ _ => Iff.rfl⟩
  refine ⟨h, link, rep, ?_, labs, ?_, ?_⟩
  · intro x
    obtain ⟨y,ne⟩ := proper x
    exact ⟨y, fun he => ne ((labs x).symm.trans (he.trans (labs y)))⟩
  · intro x c hl split
    obtain ⟨eq,_,y,lab,e⟩ := hl
    have same := congrArg read eq
    change read (own x) = _ at same
    rw [val,val] at same
    obtain ⟨b,ib,vb,db⟩ := cover _ _ e
    have ec := unique b c (ib.trans lab) vb
    subst b
    apply pair_hit h _ (cap h) (own x) c
    · apply test
      · exact (small x).trans (by omega)
      · change ∃ u ∈ us, splitAtBall (↑(X (read (own x)))) u
        rwa [val]
    · apply test _ _ db
      change ∃ u ∈ us, splitAtBall (↑(X (read c))) u
      rwa [← same]
  · intro x c _
    exact pair_hit h (fun _ => univ) (fun j => by simpa using size (h.1 j))
      (own x) c (mem_univ _) (mem_univ _)

end
end RootedBallCounts.Encoding
