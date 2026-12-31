import ProductBarycenters.Projection

namespace Split

variable {X Y : Type} {d : X → X → ℝ} {e : Y → Y → ℝ}

private theorem second_factor [Nonempty X] (hd : Space d) (he : Space e)
    (sd : Separated d) (se : Separated e) (td : Tight d) (te : Tight e)
    {b : Law (X × Y) → X × Y} (hb : Bar (addDist d e) b) :
    ∃ g, Bar e g ∧ ∀ μ, (b μ).2 = g (μ.push Prod.snd) := by
  obtain ⟨a⟩ := ‹Nonempty X›
  let g := fun ν : Law Y => (b (ν.push (Prod.mk a))).2
  have first (ν : Law Y) (x : X) : (b (ν.push (Prod.mk x))).1 = x := by
    apply sd
    refine le_antisymm (te ν (b (ν.push (Prod.mk x))).2 _ ?_) (hd.nn _ _)
    intro y
    have h := hb.1 (ν.push (Prod.mk x)) (atom (x,y))
    rw [hb.2, W_atom (hd.add he)] at h
    simpa only [addDist, Law.push, hd.self, zero_add] using h
  have row (ν : Law Y) (x : X) : b (ν.push (Prod.mk x)) = (x,g ν) := by
    refine Prod.ext (first ν x) (se _ _ (le_antisymm ?_ (he.nn _ _)))
    have h := (hb.1 _ _).trans (W_rows hd he ν x a)
    rw [addDist, first, first] at h
    change e (b (ν.push (Prod.mk x))).2 (b (ν.push (Prod.mk a))).2 ≤ 0
    linarith
  refine ⟨g, ⟨?_, ?_⟩, ?_⟩
  · intro μ ν
    have h := (hb.1 _ _).trans (W_row hd he μ ν a)
    simpa only [row, addDist, hd.self, zero_add] using h
  · intro y
    simp [g, hb.2]
  intro μ
  apply se
  refine le_antisymm (td (μ.push Prod.fst) (b μ).1 _ ?_) (he.nn _ _)
  intro x
  have h := (hb.1 _ _).trans (W_replace hd he μ x)
  rw [row, addDist, add_comm] at h
  exact h

theorem tight_rigid [Nonempty X] [Nonempty Y] (hd : Space d) (he : Space e)
    (sd : Separated d) (se : Separated e) (td : Tight d) (te : Tight e) : Rigid d e := by
  intro b hb
  obtain ⟨g, hg, hs⟩ := second_factor hd he sd se td te hb
  let turn := fun μ : Law (Y × X) => (b (μ.push Prod.swap)).swap
  have ht : Bar (addDist e d) turn := by
    constructor
    · intro μ ν
      have hswap : Short (addDist e d) (addDist d e) Prod.swap := by
        intro u v
        simp [addDist, add_comm]
      have h := (hb.1 _ _).trans (W_map (he.add hd) (hd.add he) hswap μ ν)
      simpa only [turn, addDist, Prod.fst_swap, Prod.snd_swap, add_comm] using h
    intro u
    simp [turn, hb.2]
  obtain ⟨f, hf, hfst⟩ := second_factor he hd se sd te td ht
  refine ⟨f, g, hf, hg, fun μ => Prod.ext ?_ (hs μ)⟩
  simpa [turn, Law.push_push] using hfst (μ.push Prod.swap)

end Split
