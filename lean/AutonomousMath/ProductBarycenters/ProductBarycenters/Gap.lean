import ProductBarycenters.Joint

namespace Split
variable {X : Type} {d : X → X → ℝ}

theorem gap (hd : Space d) (hx : Hyperconvex d) (μ : Law X) (r : ℝ) :
    (∃ b, ∀ x, r + d b x ≤ μ.avg (fun z => d z x)) ↔
      ∀ x y, d x y + 2*r ≤ μ.avg (fun z => d z x + d z y) := by
  constructor
  · rintro ⟨b,h⟩ x y
    rw [μ.add (fun z => d z x) (fun z => d z y)]
    linarith [h x,h y,hd.tri x b y,hd.symm x b]
  intro h
  let R (x : X) := μ.avg (fun z => d z x) - r
  have pair (x y : X) : d x y ≤ R x + R y := by
    have p := h x y
    rw [μ.add (fun z => d z x) (fun z => d z y)] at p
    unfold R
    linarith
  have nn (x : X) : 0 ≤ R x := by linarith [pair x x,hd.self x]
  obtain ⟨b,hb⟩ := hx (fun x => x) R nn pair
  refine ⟨b, fun x => ?_⟩
  rw [add_comm]
  exact le_sub_iff_add_le.mp (hb x)

theorem gap_tight (hd : Space d) (hx : Hyperconvex d) :
    Tight d ↔ ∀ (μ : Law X) (ε : ℝ), 0 < ε →
      ∃ x y, μ.avg (fun z => d z x + d z y) < d x y + ε := by
  constructor
  · intro ht μ ε hε
    by_contra h
    have pair (x y : X) : d x y + 2*(ε/2) ≤ μ.avg (fun z => d z x + d z y) := by
      rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
      exact le_of_not_gt fun e => h ⟨x,y,e⟩
    obtain ⟨b,hb⟩ := (gap hd hx μ (ε/2)).mpr pair
    linarith [ht μ b (ε/2) hb]
  intro h μ b r hb
  by_contra hr
  obtain ⟨x,y,hxy⟩ := h μ (2*r) (by linarith)
  exact hxy.not_ge ((gap hd hx μ r).mp ⟨b,hb⟩ x y)

end Split
