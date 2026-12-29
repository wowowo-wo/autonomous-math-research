import LevelTrees.UpperJoin
import LevelTrees.UpperCharge
import LevelTrees.UpperRepair

/-! # The estimates with a prescribed upper bound on the number of positive labels -/

namespace LevelTrees.Upper
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {d d' : Table V} {r : V → ℝ}
  {B : Edges V} {D : ℝ} {p : ℕ}

def highest (r : V → ℝ) := (insert 0 (univ.image r)).max' (insert_nonempty _ _)

theorem highest_nn (r : V → ℝ) : 0 ≤ highest r :=
  le_max' _ _ (mem_insert_self _ _)

theorem le_highest (r : V → ℝ) (x : V) : r x ≤ highest r :=
  le_max' _ _ (mem_insert_of_mem (mem_image_of_mem r (mem_univ x)))

theorem attain (pos : 0 < highest r) : ∃ x, r x = highest r := by
  have mem : highest r ∈ univ.image r :=
    mem_of_mem_insert_of_ne (max'_mem _ _) pos.ne'
  obtain ⟨x,_,eq⟩ := mem_image.mp mem
  exact ⟨x,eq⟩

theorem estimate_zero (hd : Metric d) (r : V → ℝ) (p : ℕ) : estimate d r 0 p = 0 := by
  have eq (A : Finset V) : mst (cap d 0) A = 0 := by
    obtain ⟨T,_,e⟩ := (mst_best (cap d 0) A).1
    rw [← e]
    exact sum_eq_zero fun _ _ => min_eq_right (hd.nn _ _)
  simp [estimate,band,eq]

theorem opt_nn (hd : Metric d) (B : Edges V) : 0 ≤ opt d B := by
  obtain ⟨_,_,eq⟩ := (opt_best d B).1
  rw [← eq]
  exact length_nn hd _

variable [DecidableEq V]

theorem potential_nn (hd : Metric d) (hr : ∀ x, 0 ≤ r x) : 0 ≤ potential d r := by
  obtain ⟨⟨E,f⟩,_,eq⟩ := (potential_best d r).1
  rw [← eq]
  exact add_nonneg (length_nn hd _) (sum_nonneg fun _ _ => hr _)

omit [Fintype V] in
theorem labels_agree (eq : ∀ e ∈ B, d e.1 e.2 = d' e.1 e.2) : labels d B = labels d' B := by
  funext x
  have same : incident d B x = incident d' B x :=
    image_congr fun e he => eq e (mem_filter.mp he).1
  simp only [labels,same]

theorem Labels.count (lab : Labels d B r) : (positive r).card ≤ 2*B.card := by
  have sub : positive r ⊆ B.image Prod.fst ∪ B.image Prod.snd := by
    intro x hx
    obtain ⟨y,h,_⟩ := lab.tight x (mem_filter.mp hx).2
    rcases h with h|h
    · exact mem_union_left _ (mem_image_of_mem Prod.fst h)
    exact mem_union_right _ (mem_image_of_mem Prod.snd h)
  rw [two_mul]
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le))

theorem bounds (hd : Metric d) (hp : 2 ≤ p) (hr : ∀ x, 0 ≤ r x)
    (size : (positive r).card ≤ p^p) :
    potential d r ≤ estimate d r (highest r) p ∧
      estimate d r (highest r) p ≤ (2*(p:ℝ)+1) * potential d r := by
  refine ⟨potential_le_estimate hd hp (highest_nn _) hr (le_highest _) size,?_⟩
  rcases (highest_nn r).eq_or_lt with z|pos
  · rw [← z,estimate_zero hd]
    exact mul_nonneg (by positivity) (potential_nn hd hr)
  exact estimate_le_potential hd hp hr (attain pos)

theorem demand_bounds (hd : Metric d) (hp : 2 ≤ p) (lab : Labels d B r)
    (size : (positive r).card ≤ p^p) :
    opt d B ≤ estimate d r (highest r) p ∧
      estimate d r (highest r) p ≤ (2*(p:ℝ)+3) * opt d B := by
  refine ⟨(opt_le_potential hd lab).trans (bounds hd hp lab.nonneg size).1,?_⟩
  rcases (highest_nn r).eq_or_lt with z|pos
  · rw [← z,estimate_zero hd]
    exact mul_nonneg (by positivity) (opt_nn hd _)
  exact estimate_le_opt hd hp lab (attain pos)

end
end LevelTrees.Upper
