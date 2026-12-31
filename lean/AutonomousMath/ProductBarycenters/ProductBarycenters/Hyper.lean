import ProductBarycenters.Base
import Mathlib.Order.Zorn

namespace Split

variable {X : Type} {d : X → X → ℝ}

def Hyperconvex (d : X → X → ℝ) :=
  ∀ {I : Type} (f : I → X) (r : I → ℝ), (∀ i, 0 ≤ r i) →
    (∀ i j, d (f i) (f j) ≤ r i + r j) → ∃ x : X, ∀ i, d x (f i) ≤ r i

/-- Extend the prescribed relation to a maximal short relation. -/
theorem hyper_injective (hd : Space d) (sep : Separated d) (hh : Hyperconvex d) :
    Injective d := by
  classical
  intro I q hq R hr
  let S : Set (Set (I × X)) := {s | ∀ a ∈ s, ∀ b ∈ s, d a.2 b.2 ≤ q a.1 b.1}
  have chain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch _
    refine ⟨⋃₀ c, ?_, fun _ hs => Set.subset_sUnion_of_mem hs⟩
    intro a ha b hb
    obtain ⟨s, hs, has⟩ := Set.mem_sUnion.mp ha
    obtain ⟨t, ht, hbt⟩ := Set.mem_sUnion.mp hb
    rcases hch.total hs ht with h | h
    · exact hc ht a (h has) b hbt
    exact hc hs a has b (h hbt)
  obtain ⟨m, hm, hshort, hmax⟩ := zorn_subset_nonempty S chain
    {a | R a.1 a.2} (fun a ha b hb => hr _ _ _ _ ha hb)
  have total : ∀ i, ∃ x, (i,x) ∈ m := by
    intro i
    obtain ⟨x, hx⟩ := hh (fun a : m => a.val.2) (fun a => q i a.val.1)
      (fun a => hq.nn _ _) (fun a b => (hshort _ a.property _ b.property).trans
        (by rw [hq.symm i a.val.1]; exact hq.tri _ _ _))
    have he : insert (i,x) m ∈ S := by
      intro a ha b hb
      rcases Set.mem_insert_iff.mp ha with rfl | ha <;>
        rcases Set.mem_insert_iff.mp hb with rfl | hb
      · exact (hd.self x).trans (hq.self i).symm |>.le
      · exact hx ⟨b,hb⟩
      · rw [hd.symm, hq.symm]
        exact hx ⟨a,ha⟩
      exact hshort a ha b hb
    exact ⟨x, hmax he (Set.subset_insert _ _) (Set.mem_insert _ _)⟩
  choose f hf using total
  refine ⟨f, fun i j => hshort _ (hf i) _ (hf j), ?_⟩
  intro i x hi
  exact sep _ _ (le_antisymm ((hshort _ (hf i) (i,x) (hm hi)).trans
    (hq.self i).le) (hd.nn _ _))

/-- Add a center to a star whose spokes have the prescribed radii. -/
theorem injective_hyper (hd : Space d) (hi : Injective d) : Hyperconvex d := by
  classical
  intro I f r hr hpair
  let w : Option I → ℝ := fun u => u.elim 0 r
  have hw : ∀ u, 0 ≤ w u := by
    rintro (_ | i)
    · exact le_rfl
    exact hr i
  let q := fun u v : Option I => if u = v then (0 : ℝ) else w u + w v
  have hq : Space q := by
    refine ⟨fun u => by simp [q], fun u v => ?_, fun u v z => ?_⟩
    · simp only [q, eq_comm (a := u) (b := v), add_comm (w u) (w v)]
    · by_cases huv : u = v
      · subst v
        simp [q]
      by_cases hvz : v = z
      · subst z
        simp [q]
      simp only [q, ite_eq_right huv, ite_eq_right hvz]
      split <;> linarith [hw u, hw v, hw z]
  let R := fun u x => ∃ i, u = some i ∧ x = f i
  have hs : ∀ u x v y, R u x → R v y → d x y ≤ q u v := by
    rintro _ _ _ _ ⟨i, rfl, rfl⟩ ⟨j, rfl, rfl⟩
    by_cases h : i = j
    · subst j
      simp [q, hd.self]
    simpa [q, w, h] using hpair i j
  obtain ⟨g, hg, he⟩ := hi q hq R hs
  refine ⟨g none, fun i => ?_⟩
  have h := hg none (some i)
  rw [he _ (f i) ⟨i, rfl, rfl⟩] at h
  simpa [q, w] using h

end Split
