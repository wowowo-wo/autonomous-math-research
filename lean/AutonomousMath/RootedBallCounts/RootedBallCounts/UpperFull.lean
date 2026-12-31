import RootedBallCounts.UpperReaders

/-! The single-part case needs only the name of one dictionary entry. -/
namespace RootedBallCounts.Encoding
open Finset Carving
noncomputable section
open scoped Classical

variable {V X D : Type*} {W : D → Type*}
variable {q s n : ℕ} {G : Distances V}
variable (H : ∀ d, Distances (W d))
    (P : ∀ h : Header D q s, ∀ j, Finset (W (h.1 j)))
    (E : X → V → V → Prop)

/-- A dictionary entry may describe a full graph. -/
def matchesEntry (d : D) (i : X) : Prop :=
  ∃ f : W d ≃ V, ∀ a b, (H d).d a b = 1 ↔ E i (f a) (f b)

def full (d : D) : Option X :=
  if h : ∃ i, matchesEntry H E d i then some h.choose else none

theorem full_hit (distinct : ∀ i j,
    (∃ w : V ≃ V, ∀ x y, E i x y ↔ E j (w x) (w y)) → i = j)
    {d : D} {i : X} (hi : matchesEntry H E d i) : full H E d = some i := by
  have ex : ∃ j, matchesEntry H E d j := ⟨i,hi⟩
  rw [full, dite_eq_left ex]
  apply congrArg some
  apply distinct
  obtain ⟨f, hf⟩ := ex.choose_spec
  obtain ⟨g, hg⟩ := hi
  refine ⟨f.symm.trans g, fun x y => ?_⟩
  have eq := (hf (f.symm x) (f.symm y)).symm.trans (hg (f.symm x) (f.symm y))
  simpa using eq

variable [∀ d, Fintype (W d)]

theorem alternative (distinct : ∀ i j,
    (∃ w : V ≃ V, ∀ x y, E i x y ↔ E j (w x) (w y)) → i = j)
    (i : X) (size : ∀ d, Fintype.card (W d) ≤ n) (cap : ∀ a d, (P a d).card ≤ q^7)
    (N : V → Finset V) (us vs : List (Set V))
    (h : Header D q s) (F : ∀ j : Fin q, Distances.Chart G (H (h.1 j)) s)
    (inj : ∀ j, Function.Injective (F j).i)
    (induced : ∀ j y z, (H (h.1 j)).d y z = 1 ↔ E i ((F j).i y) ((F j).i z))
    (unit : ∀ x y, E i x y → G.d x y = 1) (hs : 1 ≤ s)
    (close : ∀ x, ∃ j : Fin q, j.val = owner (us ++ vs) x ∧ G.d ((F j).i (F j).root) x ≤ 380*s)
    (test : ∀ j z, (H (h.1 j)).d (F j).root z ≤ 381*s →
      (∃ u ∈ us, splitAtBall (↑(N ((F j).i z))) u) → z ∈ P h j) :
    (∃ d, full H E d = some i) ∨ available (readers H P n) N us vs (E i) := by
  by_cases proper : ∀ x, ∃ y, owner (us ++ vs) x ≠ owner (us ++ vs) y
  · exact Or.inr (concrete H P size cap N us vs h F inj induced unit hs proper close test)
  push Not at proper
  obtain ⟨x, same⟩ := proper
  obtain ⟨j, lab, _⟩ := close x
  have onto : Function.Surjective (F j).i := by
    intro y
    obtain ⟨k, lk, near⟩ := close y
    have eq : k = j := Fin.ext (lk.trans ((same y).symm.trans lab.symm))
    subst k
    obtain ⟨z, ez, _⟩ := (F j).lift (F j).root y (by rw [(H _).self]; omega)
    exact ⟨z, ez⟩
  exact Or.inl ⟨h.1 j, full_hit H E distinct ⟨Equiv.ofBijective _ ⟨inj j, onto⟩, induced j⟩⟩

end
end RootedBallCounts.Encoding
