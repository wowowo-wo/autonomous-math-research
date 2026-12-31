import ProductBarycenters.Projection

namespace Split
variable {X : Type} {d : X → X → ℝ} {μ ν : Law X} {π : Law (X × X)} {b : Law X → X}

def Couples (μ ν : Law X) (π : Law (X × X)) :=
  π.push Prod.fst = μ ∧ π.push Prod.snd = ν

def CouplingBar (d : X → X → ℝ) (b : Law X → X) :=
  (∀ μ ν π, Couples μ ν π → d (b μ) (b ν) ≤ π.avg (fun z => d z.1 z.2)) ∧
  ∀ x, b (atom x) = x

theorem W_le_cost (hd : Space d) (h : Couples μ ν π) :
    W d μ ν ≤ π.avg (fun z => d z.1 z.2) := by
  rw [← h.1,← h.2]
  exact W_pair hd π Prod.fst Prod.snd

theorem Bar.coupling (hd : Space d) (hb : Bar d b) : CouplingBar d b :=
  ⟨fun μ ν _ h => (hb.1 μ ν).trans (W_le_cost hd h),hb.2⟩

theorem couples_atom (μ : Law X) (x : X) :
    Couples μ (atom x) (μ.push fun z => (z,x)) := by
  constructor <;> rw [Law.push_push]
  · exact μ.push_id
  exact μ.push_const x

theorem W_atom_cost (hd : Space d) (μ : Law X) (x : X) :
    W d μ (atom x) = (μ.push fun z => (z,x)).avg (fun z => d z.1 z.2) :=
  W_atom hd μ x

theorem CouplingBar.doss (hb : CouplingBar d b) (μ : Law X) :
    ∀ x, d (b μ) x ≤ μ.avg (fun z => d z x) := by
  intro x
  have h := hb.1 μ (atom x) _ (couples_atom μ x)
  rw [hb.2] at h
  exact h

/-- The converse uses the lower-bound formulation of transport duality as a hypothesis. -/
theorem CouplingBar.bar_of_duality (hb : CouplingBar d b)
    (dual : ∀ μ ν c, (∀ π, Couples μ ν π → c ≤ π.avg (fun z => d z.1 z.2)) →
      c ≤ W d μ ν) : Bar d b :=
  ⟨fun μ ν => dual μ ν _ (hb.1 μ ν),hb.2⟩

end Split
