import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Multicoloring.KneserData
import Multicoloring.MagicClique

namespace Multicoloring.Kneser.Design

open Module
variable {Ω ι : Type} [DecidableEq Ω] {r : ℕ} {g : Design Ω ι r}
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

/-- Saturated projections in the equality case. -/
structure Resolution (g : Design Ω ι r) (K V : Type) [Field K] [AddCommGroup V] [Module K V] where
  p : ι → Module.End K V
  idem : ∀ i x, p i (p i x) = p i x
  kill : ∀ i j, Disjoint (g.labels i) (g.labels j) → ∀ x, p i (p j x) = 0
  total : ∀ C : Finset ι, C.card = r →
    (↑C : Set ι).Pairwise (fun i j => Disjoint (g.labels i) (g.labels j)) →
    ∀ x, ∑ i ∈ C, p i x = x

namespace Resolution
variable (D : Resolution g K V)

theorem reduce {s u : ι} (h : Disjoint (g.labels s) (g.labels u)) (f : ι → V)
    (z : ∀ i, Disjoint (g.labels i) (g.labels s) →
      Disjoint (g.labels i) (g.labels u) → f i = 0) (x : V)
    (ht : ∀ C : Finset ι, C.card = r →
      (↑C : Set ι).Pairwise (fun i j => Disjoint (g.labels i) (g.labels j)) →
      ∑ i ∈ C, f i = x) : f s + f u = x := by
  classical
  obtain ⟨C,hC,hp,hs,hu,_⟩ := g.cover _ _ h
  have ne : s ≠ u := by
    rintro rfl
    obtain ⟨a, ha⟩ := g.ne s
    exact Finset.disjoint_left.mp h ha ha
  have zero : ∑ i ∈ (C.erase s).erase u, f i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp only [Finset.mem_erase] at hi
    exact z i (hp hi.2.2 hs hi.2.1) (hp hi.2.2 hu hi.1)
  have b := ht C hC hp
  rw [← Finset.add_sum_erase _ _ hs, ← Finset.add_sum_erase _ _
    (Finset.mem_erase.mpr ⟨ne.symm,hu⟩), zero, add_zero] at b
  exact b

theorem covered {s u t : ι} (h : Disjoint (g.labels s) (g.labels u))
    (sub : g.labels t ⊆ g.labels s ∪ g.labels u) (x : V) :
    D.p s (D.p t x) + D.p u (D.p t x) = D.p t x := by
  apply reduce h (fun i => D.p i (D.p t x))
  · exact fun i a b => D.kill i t ((Finset.disjoint_union_right.mpr ⟨a,b⟩).mono_right sub) x
  · exact fun C hC hp => D.total C hC hp _

theorem supported {s u t : ι} (h : Disjoint (g.labels s) (g.labels u))
    (sub : g.labels t ⊆ g.labels s ∪ g.labels u) (x : V) :
    D.p t x = D.p t (D.p s x) + D.p t (D.p u x) := by
  symm
  apply reduce h (fun i => D.p t (D.p i x))
  · exact fun i a b => D.kill t i ((Finset.disjoint_union_right.mpr ⟨a,b⟩).mono_right sub).symm x
  · intro C hC hp
    rw [← map_sum, D.total C hC hp]

theorem unique {s s' t : ι} (h : g.labels s ∩ g.labels t = g.labels s' ∩ g.labels t)
    (x : V) : D.p s (D.p t x) = D.p s' (D.p t x) := by
  obtain ⟨u,h1,h2,h3,h4⟩ := g.mate _ _ _ h
  exact add_right_cancel ((D.covered h1 h3 x).trans (D.covered h2 h4 x).symm)

theorem pair {s u v w : ι} (h : Disjoint (g.labels s) (g.labels u))
    (h' : Disjoint (g.labels v) (g.labels w))
    (eq : g.labels v ∪ g.labels w = g.labels s ∪ g.labels u) (x : V) :
    D.p s x + D.p u x = D.p v x + D.p w x := by
  have hs : g.labels s ⊆ g.labels v ∪ g.labels w := by rw [eq]; exact Finset.subset_union_left
  have hu : g.labels u ⊆ g.labels v ∪ g.labels w := by rw [eq]; exact Finset.subset_union_right
  have hv : g.labels v ⊆ g.labels s ∪ g.labels u := by rw [← eq]; exact Finset.subset_union_left
  have hw : g.labels w ⊆ g.labels s ∪ g.labels u := by rw [← eq]; exact Finset.subset_union_right
  rw [D.supported h' hs x, D.supported h' hu x, add_add_add_comm,
    D.covered h hv, D.covered h hw]

noncomputable def atom (D : Resolution g K V) (a : Ω) : Submodule K V where
  carrier := {x | ∀ i, D.p i x = if a ∈ g.labels i then x else 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy i
    rw [map_add, hx, hy]
    split <;> simp
  smul_mem' := by
    intro c x hx i
    rw [map_smul, hx]
    split <;> simp

theorem singleton {a : Ω} {t s : ι} (h : g.labels s ∩ g.labels t = {a})
    (x : V) : D.p s (D.p t x) ∈ D.atom a := by
  have ht : a ∈ g.labels t := (Finset.mem_inter.mp (h.symm ▸ Finset.mem_singleton_self a :
    a ∈ g.labels s ∩ g.labels t)).2
  have z (i : ι) (hi : a ∉ g.labels i) : D.p i (D.p s (D.p t x)) = 0 := by
    obtain ⟨u,hu,hui⟩ := g.avoid t i a ht hi
    rw [D.unique (h.trans hu.symm) x, D.kill i u hui.symm]
  intro i
  split
  · rename_i hi
    obtain ⟨u,hu,_,_,_⟩ := g.mate i i i rfl
    obtain ⟨C,hC,hp,hm,_⟩ := g.cover _ _ hu
    have eq := D.total C hC hp (D.p s (D.p t x))
    rw [Finset.sum_eq_single_of_mem i hm] at eq
    · exact eq
    · exact fun j hj ne => z j fun hja => Finset.disjoint_left.mp (hp hj hm ne) hja hi
  · exact z i ‹_›

theorem decompose (t : ι) :
    LinearMap.range (D.p t) = ⨆ a ∈ g.labels t, D.atom a := by
  classical
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    suffices h : ∀ J : Finset Ω, J ⊆ g.labels t → ∀ s, g.labels s ∩ g.labels t = J →
        D.p s (D.p t x) ∈ ⨆ a ∈ g.labels t, D.atom a by
      simpa only [D.idem] using h _ (Finset.Subset.refl _) t (Finset.inter_self _)
    intro J
    induction J using Finset.induction_on with
    | empty =>
      intro _ s hs
      rw [D.kill s t (Finset.disjoint_iff_inter_eq_empty.mpr hs)]
      exact Submodule.zero_mem _
    | @insert a J ha ih =>
      intro hj s hs
      have hat := hj (Finset.mem_insert_self a J)
      have hJ := Finset.Subset.trans (Finset.subset_insert a J) hj
      obtain ⟨u,v,hu,hv,huv⟩ := g.split t {a} J (Finset.singleton_subset_iff.mpr hat)
        hJ (Finset.disjoint_singleton_left.mpr ha)
      obtain ⟨w,z,hwz,heq,hz⟩ := g.repartition u v t huv
      have hw : g.labels w ∩ g.labels t = insert a J := by
        have e := congrArg (fun B : Finset Ω => B ∩ g.labels t) heq
        simp only [Finset.union_inter_distrib_right, hu, hv,
          Finset.disjoint_iff_inter_eq_empty.mp hz, Finset.union_empty,
          Finset.singleton_union] at e
        exact e
      have e := D.pair huv hwz heq (D.p t x)
      rw [D.kill z t hz, add_zero] at e
      rw [D.unique (hs.trans hw.symm), ← e]
      exact Submodule.add_mem _ ((le_iSup_of_le a (le_iSup_of_le hat le_rfl) :
        D.atom a ≤ ⨆ b ∈ g.labels t, D.atom b) (D.singleton hu x)) (ih hJ v hv)
  · refine iSup₂_le fun a ha x hx => ⟨x, ?_⟩
    exact (hx t).trans (ite_eq_left ha)

theorem stable (S : Finset Ω) (i : ι) (x : V) (hx : x ∈ ⨆ a ∈ S, D.atom a) :
    D.p i x ∈ ⨆ a ∈ S, D.atom a := by
  induction S using Finset.induction_on generalizing x with
  | empty => simp at hx; simp [hx]
  | @insert a S ha ih =>
    rw [Finset.iSup_insert] at hx ⊢
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add]
    have h : D.p i y ∈ D.atom a := by
      rw [hy i]
      split
      · exact hy
      · exact Submodule.zero_mem _
    exact Submodule.mem_sup.mpr ⟨_,h,_,ih _ hz,rfl⟩

theorem independent (a : Ω) (S : Finset Ω) (ha : a ∉ S) :
    Disjoint (D.atom a) (⨆ b ∈ S, D.atom b) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert b S hb ih =>
    rw [Finset.iSup_insert]
    simp only [Finset.mem_insert, not_or] at ha
    obtain ⟨t,hat,hbt⟩ := g.separate a b ha.1
    apply Submodule.disjoint_def.mpr
    intro x hx h
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp h
    have eq : D.p t (y+z) = y + z := (hx t).trans (ite_eq_left hat)
    rw [map_add, hy t, ite_eq_right hbt, zero_add] at eq
    exact Submodule.disjoint_def.mp (ih ha.2) _ hx (eq ▸ D.stable S t z hz)

theorem atom_rank [FiniteDimensional K V] (S : Finset Ω) :
    finrank K ↥(⨆ a ∈ S, D.atom a) = ∑ a ∈ S, finrank K (D.atom a) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.iSup_insert, Finset.sum_insert ha, ← ih]
    have eq := Submodule.finrank_sup_add_finrank_inf_eq (D.atom a) (⨆ b ∈ S, D.atom b)
    rw [(D.independent a S ha).eq_bot] at eq
    simpa using eq

end Resolution

end Multicoloring.Kneser.Design
