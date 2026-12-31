import ProductBarycenters.Coupling
import ProductBarycenters.Rigidity

namespace Split

variable {X Y : Type} {d : X → X → ℝ} {e : Y → Y → ℝ}
    {b : Law (X × Y) → X × Y}

def CoupledSplits (b : Law (X × Y) → X × Y) (d : X → X → ℝ) (e : Y → Y → ℝ) :=
  ∃ f g, CouplingBar d f ∧ CouplingBar e g ∧
    ∀ μ, b μ = (f (μ.push Prod.fst), g (μ.push Prod.snd))

def CoupledRigid (d : X → X → ℝ) (e : Y → Y → ℝ) :=
  ∀ b, CouplingBar (addDist d e) b → CoupledSplits b d e

theorem CoupledSplits.flip (h : CoupledSplits b d e) :
    CoupledSplits (fun μ => (b (μ.push Prod.swap)).swap) e d := by
  obtain ⟨f,g,hf,hg,hb⟩ := h
  exact ⟨g,f,hg,hf,fun μ => by simp [hb, Law.push_push]⟩

private theorem pair_bound {I Z : Type} {q : Z → Z → ℝ} {a : Law Z → Z}
    (ha : CouplingBar q a) (π : Law I) (u v : I → Z) :
    q (a (π.push u)) (a (π.push v)) ≤ π.avg (fun i => q (u i) (v i)) :=
  ha.1 _ _ (π.push fun i => (u i,v i)) ⟨rfl,rfl⟩

theorem CouplingBar.flip (h : CouplingBar (addDist d e) b) :
    CouplingBar (addDist e d) (fun μ => (b (μ.push Prod.swap)).swap) := by
  constructor
  · intro μ ν π hp
    simp only [← hp.1, ← hp.2, Law.push_push]
    simpa only [addDist, Prod.fst_swap, Prod.snd_swap, add_comm] using
      pair_bound h π (fun z => z.1.swap) (fun z => z.2.swap)
  intro u
  simp [h.2]

private theorem coupled_second [Nonempty X] (hd : Space d) (he : Space e)
    (sd : Separated d) (se : Separated e) (td : Tight d) (te : Tight e)
    {b : Law (X × Y) → X × Y} (hb : CouplingBar (addDist d e) b) :
    ∃ g, CouplingBar e g ∧ ∀ μ, (b μ).2 = g (μ.push Prod.snd) := by
  obtain ⟨a⟩ := ‹Nonempty X›
  let g := fun ν : Law Y => (b (ν.push (Prod.mk a))).2
  have first (ν : Law Y) (x : X) : (b (ν.push (Prod.mk x))).1 = x := by
    apply sd
    refine le_antisymm (te ν (b (ν.push (Prod.mk x))).2 _ ?_) (hd.nn _ _)
    intro y
    have h := hb.doss (ν.push (Prod.mk x)) (x,y)
    simpa only [addDist, Law.push, hd.self, zero_add] using h
  have row (ν : Law Y) (x : X) : b (ν.push (Prod.mk x)) = (x,g ν) := by
    refine Prod.ext (first ν x) (se _ _ (le_antisymm ?_ (he.nn _ _)))
    have h := pair_bound hb ν (Prod.mk x) (Prod.mk a)
    simp only [addDist, first, he.self, add_zero, Law.const] at h
    change e (b (ν.push (Prod.mk x))).2 (b (ν.push (Prod.mk a))).2 ≤ 0
    linarith
  refine ⟨g, ⟨?_, ?_⟩, ?_⟩
  · intro μ ν π hp
    rw [← hp.1, ← hp.2]
    have h := pair_bound hb π (fun z => (a,z.1)) (fun z => (a,z.2))
    rw [addDist] at h
    simp only [addDist, hd.self, zero_add] at h
    exact (le_add_of_nonneg_left (hd.nn _ _)).trans h
  · intro y
    simp [g, hb.2]
  intro μ
  apply se
  refine le_antisymm (td (μ.push Prod.fst) (b μ).1 _ ?_) (he.nn _ _)
  intro x
  have h := pair_bound hb μ (fun z => z) (fun z => (x,z.2))
  rw [Law.push_id, ← Law.push_push μ Prod.snd (Prod.mk x), row] at h
  simp only [addDist, he.self, add_zero] at h
  rw [add_comm]
  exact h

theorem tight_coupledRigid [Nonempty X] [Nonempty Y] (hd : Space d) (he : Space e)
    (sd : Separated d) (se : Separated e) (td : Tight d) (te : Tight e) : CoupledRigid d e := by
  intro b hb
  obtain ⟨g, hg, hs⟩ := coupled_second hd he sd se td te hb
  obtain ⟨f, hf, hfst⟩ := coupled_second he hd se sd te td hb.flip
  refine ⟨f, g, hf, hg, fun μ => Prod.ext ?_ (hs μ)⟩
  simpa [Law.push_push] using hfst (μ.push Prod.swap)

end Split
