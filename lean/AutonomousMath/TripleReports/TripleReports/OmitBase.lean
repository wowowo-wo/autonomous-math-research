import TripleReports.ExamplesFull
import TripleReports.Reports
import TripleReports.Cap

/-! # Extending a pair of metrics at one vertex

Start with the extremizers for the full metric and place the distinguished
pair at any prescribed labels. Giving a third vertex constant distance to
every other label makes both metrics fixed by clipping.
-/

namespace TripleReports.Omit

variable {V : Type} [Fintype V] {x y z : V} {R : ℝ}

open Examples

/-- The two chosen labels receive indices 0 and 1. Other labels can use
any distinct indices above them. -/
private theorem relabel (xy : x ≠ y) :
    ∃ (n : ℕ) (f : V → Fin n), Function.Injective f ∧
      (∀ i, label (f i) = .x ↔ i = x) ∧ (∀ i, label (f i) = .y ↔ i = y) := by
  classical
  let g := Fintype.equivFin V
  let f : V → Fin (Fintype.card V + 2) := fun i =>
    if i = x then ⟨0,by omega⟩ else if i = y then ⟨1,by omega⟩
    else ⟨(g i).val+2,by omega⟩
  refine ⟨_,f,?_,?_,?_⟩
  · intro i j eq
    have e := congrArg Fin.val eq
    unfold f at e
    split_ifs at e <;> simp only at e <;> first | omega | exact g.injective (Fin.ext (by omega)) |
      solve_by_elim [Eq.trans,Eq.symm]
  · intro i
    unfold f label
    split_ifs <;> simp_all
  intro i
  unfold f label
  split_ifs <;> simp_all

omit [Fintype V] in
private theorem pull {n : ℕ} {d : ArrayOn (Fin n)} (hd : IsMetric d)
    {f : V → Fin n} (hf : Function.Injective f) : IsMetric (fun i j => d (f i) (f j)) :=
  ⟨fun _ _ => hd.nonneg _ _,fun _ => hd.refl _,fun _ _ ne => hd.pos _ _ (hf.ne ne),
   fun _ _ => hd.symm _ _,fun _ _ _ => hd.triangle _ _ _⟩

/-- The first table can exceed the report factor only on the pair `xy`. -/
theorem base (hr : 1 ≤ R) (xy : x ≠ y) :
    ∃ d e : ArrayOn V, IsMetric d ∧ IsMetric e ∧ Agree R d e ∧
      d x y = fullFactor R * e x y ∧
      (∀ i j, d i j ≤ fullFactor R) ∧ (∀ i j, e i j ≤ R^2+1) ∧
      ∀ i j, i ≠ j → ({i,j} : Set V) ≠ {x,y} → Near R (d i j) (e i j) := by
  obtain ⟨n,f,hf,hx,hy⟩ := relabel xy
  have c := full_certified hr
  let d : ArrayOn V := fun i j => left (fullTable R) (f i) (f j)
  let e : ArrayOn V := fun i j => right (fullTable R) (f i) (f j)
  have hd : IsMetric d := pull (c.left n) hf
  have he : IsMetric e := pull (c.right n) hf
  have ha : Agree R d e := fun i j k ij ik jk =>
    c.agree n (f i) (f j) (f k) (hf.ne ij) (hf.ne ik) (hf.ne jk)
  have off (i j : V) (ne : i ≠ j) :
      (d i j,e i j) = fullTable R (label (f i)) (label (f j)) := by
    change pair (fullTable R) (f i) (f j) = _
    rw [pair,ite_eq_right (hf.ne ne)]
  obtain ⟨ht,hs,_,n₂,n₃⟩ := elementary hr
  have big : R^3 ≤ fullFactor R := by unfold fullFactor; linarith
  have upper (i j : V) : d i j ≤ fullFactor R ∧ e i j ≤ R^2+1 := by
    by_cases ne : i = j
    · rw [ne,hd.refl,he.refl]
      constructor <;> linarith
    have h := off i j ne
    have hi : 1 ≤ R^2+1 := by linarith
    have hi' : R^2 ≤ R^2+1 := by linarith
    change (d i j,e i j).1 ≤ _ ∧ (d i j,e i j).2 ≤ _
    rw [h]
    cases label (f i) <;> cases label (f j) <;>
      first | exact ⟨le_rfl,hi⟩ |
              exact ⟨big,hi'⟩ |
              exact ⟨ht.trans big,hi'⟩
  refine ⟨d,e,hd,he,ha,?_,fun i j => (upper i j).1,fun i j => (upper i j).2,?_⟩
  · change (d x y,e x y).1 = fullFactor R * (d x y,e x y).2
    rw [off x y xy,(hx x).mpr rfl,(hy y).mpr rfl]
    exact (mul_one _).symm
  intro i j ne miss
  change Near R (d i j,e i j).1 (d i j,e i j).2
  rw [off i j ne]
  cases a : label (f i) <;> cases b : label (f j) <;> (try first | exact n₂ | exact n₃)
  · exact (miss (by rw [(hx _).mp a,(hy _).mp b])).elim
  exact (miss (by rw [(hy _).mp a,(hx _).mp b,Set.pair_comm])).elim


/-- Replace every distance from `z` to another point by the same upper
bound. The star at that level certifies that no distance is clipped. -/
theorem star (hn : 5 ≤ Fintype.card V) {d : ArrayOn V} (hd : IsMetric d)
    (z : V) {u : ℝ} (bound : ∀ i j, d i j ≤ u) :
    ∃ g : ArrayOn V, IsMetric g ∧ clip g = g ∧
      (∀ i j, i ≠ z → j ≠ z → g i j = d i j) ∧ (∀ i, i ≠ z → g i z = u) := by
  classical
  let g : ArrayOn V := fun i j => if i ≠ j ∧ (i = z ∨ j = z) then u else d i j
  have le (i j : V) : d i j ≤ g i j := by
    unfold g
    split
    · exact bound i j
    exact le_rfl
  have hi (i j : V) : g i j ≤ u := by
    unfold g
    split
    · exact le_rfl
    exact bound i j
  have nn (i j : V) := (hd.nonneg i j).trans (le i j)
  have symm (i j : V) : g i j = g j i := by
    unfold g
    simp only [ne_comm, or_comm, hd.symm i j]
  have metric : IsMetric g := by
    refine ⟨nn,fun i => by simp [g,hd.refl],fun i j ne => (hd.pos i j ne).trans_le (le i j),
      symm,fun i j k => ?_⟩
    by_cases h : i ≠ k ∧ (i = z ∨ k = z)
    · have legs : i ≠ j ∧ (i = z ∨ j = z) ∨ j ≠ k ∧ (j = z ∨ k = z) := by grind
      rcases legs with ij|jk
      · have h₁ : g i j = u := ite_eq_left ij
        exact (hi i k).trans (h₁.ge.trans (le_add_of_nonneg_right (nn j k)))
      have h₂ : g j k = u := ite_eq_left jk
      exact (hi i k).trans (h₂.ge.trans (le_add_of_nonneg_left (nn i j)))
    have eq : g i k = d i k := ite_eq_right h
    rw [eq]
    exact (hd.triangle i j k).trans (add_le_add (le i j) (le j k))
  have arm (i : V) (ne : i ≠ z) : g i z = u := ite_eq_left ⟨ne,.inr rfl⟩
  have reach (i : V) : (long g u).Reachable z i := by
    by_cases h : i = z
    · rw [h]
    have e := arm i h
    exact SimpleGraph.Adj.reachable ⟨Ne.symm h,by rw [symm,e],e.ge⟩
  have big : Big g u z := by
    let f : V → {j // (long g u).Reachable z j} := fun j => ⟨j,reach j⟩
    have inj : Function.Injective f := fun _ _ h => congrArg Subtype.val h
    rw [← Nat.card_eq_fintype_card] at hn
    exact hn.trans (Nat.card_le_card_of_injective f inj)
  have caps (i : V) : u ≤ cap g i := (le_cap hn nn i u).mpr (big.of_reachable (reach i))
  refine ⟨g,metric,?_,fun i j a b => by simp [g,a,b],arm⟩
  funext i j
  exact min_eq_left ((hi i j).trans (le_min (caps i) (caps j)))

end TripleReports.Omit
