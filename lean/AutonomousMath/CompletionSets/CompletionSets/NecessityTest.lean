import CompletionSets.NecessityLine

/-! # Triangle and four-point restrictions on the weights -/

namespace CompletionSets.Necessity
noncomputable section
open scoped Classical

variable {X : Type*}

variable {a b c d : X} {w : Table X}

/-- The unit-radius implication when an infimum need not be attained. -/
def ApproxTest (w : Table X) : Prop :=
  ∀ L U L' U', Sharp L U → Sharp L' U' → Within w L L' → Within w U U' →
    ∀ K : ℝ, 1 < K → Transfer (fun x y => K*w x y) L U L' U'

theorem weaken (nn : ∀ x y, 0 ≤ w x y) (test : EndpointTest w) : ApproxTest w := by
  intro L U L' U' B C lo hi K hk q fit
  obtain ⟨s,hs,near⟩ := test _ _ _ _ B C lo hi q fit
  refine ⟨s,hs,fun x y => ?_⟩
  have cost := mul_le_mul_of_nonneg_right hk.le (nn x y)
  rw [one_mul] at cost
  exact ⟨(near x y).1.trans (add_le_add_right cost _),(near x y).2.trans (add_le_add_right cost _)⟩

private theorem limit {p q : ℝ} (hn : 0 ≤ q) (bound : ∀ K : ℝ, 1 < K → p ≤ K*q) : p ≤ q := by
  by_contra! lt
  have pos : 0 < q+1 := by linarith
  have δ := div_pos (sub_pos.mpr lt) pos
  have le := bound (1+(p-q)/(q+1)) (by linarith)
  linarith only [le,δ,div_mul_cancel₀ (p-q) pos.ne']

/-- Increasing the outer pair and shortening the inner pair force an
increase of the total length of the two remaining steps. When b = c the
inner step has length zero in both metrics. -/
theorem Order.obstruction (h : Order a b c d) (nn : ∀ x y, 0 ≤ w x y)
    (sym : ∀ x y, w x y = w y x) (test : ApproxTest w) :
    w a d + (if b = c then 0 else w b c) ≤ w a b + w c d := by
  let s := if b = c then (0:ℝ) else 1 + w b c
  let B := 2+s+w a d+w b c
  let P := marks a b c d
  let r := prescribed a d (2+s) (1+w b c)
  let r' := prescribed a d (2+s+w a d) 1
  have ns : 0 ≤ s := by
    unfold s
    split
    · exact le_rfl
    exact add_nonneg zero_le_one (nn b c)
  have lo : 1 ≤ 2+s := by linarith only [ns]
  have hi : 2+s ≤ B := by unfold B; linarith only [nn a d,nn b c]
  have inner : 1 ≤ 1 + w b c := le_add_of_nonneg_right (nn b c)
  have first : Values P r B := h.values lo hi inner (by
    unfold B
    linarith only [nn a d,lo])
  have second : Values P r' B := h.values (lo.trans (le_add_of_nonneg_right (nn a d)))
    (le_add_of_nonneg_right (nn b c)) le_rfl (lo.trans hi)
  obtain ⟨q,fit,ab,cd⟩ := h.witness ns hi inner (fun bc => ite_eq_left bc)
    (fun bc => ite_eq_right bc)
  have step := test _ _ _ _ (box_sharp h.matching first) (box_sharp h.matching second)
    (h.close nn sym _ 1) (h.close nn sym _ B)
  apply limit (add_nonneg (nn a b) (nn c d))
  intro K hk
  obtain ⟨p,hp,near⟩ := step K hk q fit
  have ad : 2+s+w a d ≤ p a d := by
    have l := (hp.2 a d).1
    rw [box_eq 1 h.ad (show P a d from .inl ⟨rfl,rfl⟩)] at l
    simpa [r',prescribed] using l
  have bc (ne : b ≠ c) : p b c ≤ 1 := by
    have l := (hp.2 b c).2
    rw [box_eq B ne (show P b c from .inr (.inr (.inl ⟨rfl,rfl⟩)))] at l
    simpa [r',prescribed,h.ab.symm,h.bd] using l
  have path : 2+s+w a d ≤ 1+K*w a b+p b c+(1+K*w c d) := by
    linarith only [ad,hp.1.tri a c d,hp.1.tri a b c,(near a b).2,(near c d).2,ab,cd]
  by_cases eq : b = c
  · rw [ite_eq_left eq]
    rw [show s = 0 from ite_eq_left eq,eq,hp.1.diag] at path
    rw [eq]
    linarith only [path]
  rw [ite_eq_right eq]
  rw [show s = 1+w b c from ite_eq_right eq] at path
  linarith only [path,bc eq]

def Triangle (w : Table X) : Prop :=
  ∀ a b c, a ≠ b → a ≠ c → b ≠ c → w a c ≤ w a b + w b c

def Balance (w : Table X) : Prop :=
  ∀ a b c d, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    w a d + w b c = w a b + w c d

theorem triangle (nn : ∀ x y, 0 ≤ w x y) (sym : ∀ x y, w x y = w y x)
    (test : ApproxTest w) : Triangle w := by
  intro a b c ab ac bc
  have h : Order a b b c := ⟨ab,ab,ac,bc,bc⟩
  simpa using h.obstruction nn sym test

theorem balance (nn : ∀ x y, 0 ≤ w x y) (sym : ∀ x y, w x y = w y x)
    (test : ApproxTest w) : Balance w := by
  intro a b c d ab ac ad bc bd cd
  have h : Order a b c d := ⟨ab,ac,ad,bd,cd⟩
  have g : Order a d c b := ⟨ad,ac,ab,bd.symm,bc.symm⟩
  refine le_antisymm ?_ ?_
  · simpa only [ite_eq_right bc] using h.obstruction nn sym test
  simpa only [ite_eq_right cd.symm,sym d c,sym c b] using g.obstruction nn sym test

end
end CompletionSets.Necessity
