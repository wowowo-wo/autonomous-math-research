import IntervalLink.Components

/-! # From a graph on all intervals to interleaved presentations -/
namespace IntervalLink
variable {V : Type} [LinearOrder V] {D : V → V → ℝ} {q : ℝ} {E : Finset (V × V)}
open Linear

/-- It suffices to test the span of each pair. -/
theorem Serves.interval (h : Serves D E q) (hd : Metric D) (hq : 0 ≤ q)
    {I : Segment V} {t : ℝ} {x y : V} (hx : x ∈ points I) (hy : y ∈ points I)
    (e : D x y ≤ t) {c : V → Prop}
    (hc : ∀ a b, (a,b) ∈ E → a ∈ points I → b ∈ points I → D a b ≤ q*t → (c a ↔ c b)) :
    c x ↔ c y := by
  have aux (x y : V) (hx : x ∈ points I) (hy : y ∈ points I)
      (e : D x y ≤ t) (lt : x < y) : c x ↔ c y := by
    have s : Set.Icc x y ⊆ points I := Set.Icc_subset_Icc hx.1 hy.2
    exact h x y lt c fun a b ab u v f =>
      hc a b ab (s u) (s v) (f.trans (mul_le_mul_of_nonneg_left e hq))
  rcases lt_trichotomy x y with f|rfl|f
  · exact aux _ _ hx hy e f
  · rfl
  · exact (aux _ _ hy hx ((hd.symm _ _).trans_le e) f).symm

namespace Linear
variable [Fintype V] (K : Type) [Field K] (b : ℕ)
open scoped Classical

theorem mem_row {I : Segment V} {x y : V} {t : ℝ} (hx : x ∈ points I) (hy : y ∈ points I)
    (h : D x y ≤ t) (i : Fin b) : row K b x y i ∈ (system D K b).rel I t :=
  generator_mem points K (fun p : (V × V) × Fin b => seg p.1.1 p.1.2)
    (fun p => D p.1.1 p.1.2) (fun p => row K b p.1.1 p.1.2 p.2)
    ((x,y),i) I t ⟨seg_le.mpr ⟨hx,hy⟩,h⟩

theorem graph_rows (hd : Metric D) (hq : 0 ≤ q) (h : Serves D E q) :
    Sandwich points (system D K b) q (E.card * b) := by
  let J := (↥E) × Fin b
  let place (p : J) := seg p.1.val.1 p.1.val.2
  let time (p : J) := D p.1.val.1 p.1.val.2
  let w (p : J) := row K b p.1.val.1 p.1.val.2 p.2
  refine ⟨J,inferInstance,place,time,w,by simp [J],fun _ => hd.nonneg _ _,fun I t _ => ⟨?_,?_⟩⟩
  · apply generated_le
    intro j h
    obtain ⟨hx,hy⟩ := seg_le.mp h.1
    exact mem_row K b hx hy h.2 _
  · apply generated_le
    rintro ⟨⟨x,y⟩,i⟩ ⟨a,e⟩
    obtain ⟨hx,hy⟩ := seg_le.mp (show points (seg x y) ⊆ points I from a)
    let T := generated points K place time w I (q*t)
    let c := fun u => row K b x u i ∈ T
    have cc : ∀ a b', (a,b') ∈ E → a ∈ points I → b' ∈ points I →
        D a b' ≤ q*t → (c a ↔ c b') := by
      intro u v uv hu hv d
      have m : row K b u v i ∈ T :=
        generator_mem points K place time w (⟨(u,v),uv⟩,i) I _ ⟨seg_le.mpr ⟨hu,hv⟩,d⟩
      constructor
      · intro g
        dsimp only [c] at g ⊢
        exact (show row K b x u i + row K b u v i = row K b x v i by unfold row; abel) ▸
          T.add_mem g m
      · intro g
        dsimp only [c] at g ⊢
        exact (show row K b x v i - row K b u v i = row K b x u i by unfold row; abel) ▸
          T.sub_mem g m
    exact (h.interval hd hq hx hy e cc).mp (by simp [c,row])

theorem graph_budget {c : ℝ} (hd : Metric D) (hc : 1 ≤ c) (h : Serves D E (c*c)) :
    QuotientBudget points (system D K b) hc (E.card * b) :=
  (cost_iff K b hd hc).mpr (graph_rows K b hd (mul_self_nonneg _) h)

end Linear
end IntervalLink
