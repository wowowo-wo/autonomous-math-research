import TripleReports.Reports
import TripleReports.Factors

/-! A single metric estimate for any collection of required accuracies. -/
namespace TripleReports

variable {V I : Type}

/-- A bounded family of metrics has a least dominating metric. -/
theorem metric_sup [Nonempty I] (d : I → ArrayOn V) (hd : ∀ i, IsMetric (d i))
    (bound : ∀ x y, BddAbove (Set.range fun i => d i x y)) :
    IsMetric (fun x y => ⨆ i, d i x y) := by
  have le (i : I) (x y : V) : d i x y ≤ ⨆ j, d j x y := le_ciSup (bound x y) i
  obtain ⟨i⟩ := ‹Nonempty I›
  refine ⟨fun x y => ((hd i).nonneg x y).trans (le i x y),?_,
    fun x y n => ((hd i).pos x y n).trans_le (le i x y),?_,?_⟩
  · intro x
    exact le_antisymm (ciSup_le fun j => ((hd j).refl x).le)
      (((hd i).refl x).ge.trans (le i x x))
  · intro x y
    exact congrArg iSup (funext fun j => (hd j).symm x y)
  intro x y z
  exact ciSup_le fun j => ((hd j).triangle x y z).trans (add_le_add (le j x y) (le j y z))

theorem IsMetric.divide {d : ArrayOn V} (hd : IsMetric d) {r : ℝ} (hr : 0 < r) :
    IsMetric (fun x y => d x y / r) := by
  refine ⟨fun x y => div_nonneg (hd.nonneg x y) hr.le,fun x => by rw [hd.refl,zero_div],
    fun x y ne => div_pos (hd.pos x y ne) hr,fun x y => by rw [hd.symm x y],?_⟩
  intro x y z
  rw [← add_div]
  exact div_le_div_of_nonneg_right (hd.triangle x y z) hr.le

theorem metric_exists (V : Type) : ∃ d : ArrayOn V, IsMetric d := by
  classical
  refine ⟨fun x y => if x = y then 0 else 1,?_,?_,?_,?_,?_⟩
  · intros; split <;> norm_num
  · simp
  · intro x y n; simp [n]
  · intro x y; simp [eq_comm]
  · intro x y z; split_ifs <;> first | norm_num1; done | grind

abbrev Target (V : Type) := ArrayOn V → ArrayOn V

/-- The same rule is used for every permitted multiplicative noise level. -/
def Attains (f : Target V) (S : ℝ → Prop) (g : ℝ → ℝ) : Prop :=
  ∃ D : Report V → ArrayOn V, (∀ T, IsMetric (D T)) ∧
    ∀ (T : Report V) (A : ℝ), S A → ∀ d, IsMetric d → ReportsNear A (table d) T →
      ∀ x y, Near (g A) (f d x y) (D T x y)

def Simultaneous (f : Target V) (g : ℝ → ℝ) := Attains f (fun A => 1 ≤ A) g

def AtRadius (f : Target V) (Q K : ℝ) := Attains f (fun A => A = Q) (fun _ => K)

/-- The sharp ambiguity is realized on a pair at each ratio. -/
structure Sharp (f : Target V) (F : ℝ → ℝ) : Prop where
  metric : ∀ ⦃d⦄, IsMetric d → IsMetric (f d)
  upper : ∀ ⦃A⦄, 1 ≤ A → ∀ ⦃d e⦄, IsMetric d → IsMetric e → Agree A d e →
    ∀ x y, f d x y ≤ F A * f e x y
  exactPair : ∀ A, 1 ≤ A → ∃ (d e : ArrayOn V) (x y : V), x ≠ y ∧
    IsMetric d ∧ IsMetric e ∧ Agree A d e ∧ f d x y = F A * f e x y

variable {f : Target V} {F g : ℝ → ℝ} {S : ℝ → Prop}

/-- Every common report must accommodate the two target distances. -/
theorem Sharp.necessary (h : Sharp f F) (hs : ∀ A, S A → 1 ≤ A)
    (hg : ∀ A, S A → 1 ≤ g A) (a : Attains f S g) (A B : ℝ) (ha : S A) (hb : S B) :
    F (A*B) ≤ g A*g B := by
  obtain ⟨D,_,b⟩ := a
  obtain ⟨d,e,x,y,ne,hd,he,k,r⟩ := h.exactPair _ (one_le_mul_of_one_le_of_one_le (hs _ ha) (hs _ hb))
  obtain ⟨T,p,q⟩ := common_report (hs _ ha) (hs _ hb) hd he k
  have v := (b T A ha d hd p x y).trans (b T B hb e he q x y).symm
    (zero_le_one.trans (hg A ha)) (zero_le_one.trans (hg B hb))
  exact le_of_mul_le_mul_right (r.ge.trans v.1) ((h.metric he).pos x y ne)

def Fits (S : ℝ → Prop) (T : Report V) :=
  ∃ A d, S A ∧ IsMetric d ∧ ReportsNear A (table d) T

structure Estimate (f : Target V) (S : ℝ → Prop) (g : ℝ → ℝ)
    (m₀ : ArrayOn V) (T : Report V) (m : ArrayOn V) : Prop where
  metric : IsMetric m
  accuracy : ∀ (A : ℝ), S A → ∀ d, IsMetric d → ReportsNear A (table d) T →
    ∀ x y, Near (g A) (f d x y) (m x y)
  least : Fits S T → ∀ x y b, (∀ A, S A → ∀ d, IsMetric d → ReportsNear A (table d) T →
    f d x y ≤ g A * b) → m x y ≤ b
  fallback : ¬ Fits S T → m = m₀

/-- Pairwise compatibility at every coordinate suffices for an entire family
of error balls to have a common metric. It even has a pointwise least one. -/
theorem common_metric [Nonempty I] (z : I → ArrayOn V) (r : I → ℝ)
    (metric : ∀ i, IsMetric (z i)) (pos : ∀ i, 0 < r i)
    (pair : ∀ i j x y, z i x y ≤ r i * r j * z j x y) :
    ∃ m, IsMetric m ∧ (∀ i x y, Near (r i) (z i x y) (m x y)) ∧
      ∀ x y b, (∀ i, z i x y ≤ r i*b) → m x y ≤ b := by
  let c (i : I) := fun x y => z i x y / r i
  have bound (i j : I) (x y : V) : c i x y ≤ r j * z j x y := by
    apply (div_le_iff₀ (pos i)).mpr
    rw [mul_comm _ (r i),← mul_assoc]
    exact pair i j x y
  have bd (x y : V) : BddAbove (Set.range fun i => c i x y) := by
    obtain ⟨j⟩ := ‹Nonempty I›
    exact ⟨r j * z j x y,Set.forall_mem_range.mpr fun i => bound i j x y⟩
  refine ⟨_,metric_sup c (fun i => (metric i).divide (pos i)) bd,?_,?_⟩
  · intro j x y
    exact ⟨by rw [mul_comm]; exact (div_le_iff₀ (pos j)).mp (le_ciSup (bd x y) j),
      ciSup_le fun i => bound i j x y⟩
  intro x y b hb
  exact ciSup_le fun i => (div_le_iff₀' (pos i)).mpr (hb i)

/-- Each potential input contributes its target metric divided by its own
error allowance. Take their supremum coordinate by coordinate. -/
theorem Sharp.estimate (h : Sharp f F) (hs : ∀ A, S A → 1 ≤ A)
    (hg : ∀ A, S A → 1 ≤ g A) (p : ∀ A B, S A → S B → F (A*B) ≤ g A*g B) :
    ∀ {m₀ : ArrayOn V}, IsMetric m₀ → ∀ T : Report V, ∃ m, Estimate f S g m₀ T m := by
    intro m₀ hm T
    let J := {v : ℝ × ArrayOn V // S v.1 ∧ IsMetric v.2 ∧ ReportsNear v.1 (table v.2) T}
    by_cases hj : Nonempty J
    · let r (v : J) := g v.val.1
      let z (v : J) := f v.val.2
      have pos (v : J) : 0 < r v := zero_lt_one.trans_le (hg _ v.property.1)
      have metric (v : J) : IsMetric (z v) := h.metric v.property.2.1
      have bound (i j : J) (x y : V) : z i x y ≤ r i * r j * z j x y := by
        have ai := hs _ i.property.1
        have aj := hs _ j.property.1
        have he := i.property.2.2.trans j.property.2.2.symm
          (zero_le_one.trans ai) (zero_le_one.trans aj)
        exact (h.upper (one_le_mul_of_one_le_of_one_le ai aj) i.property.2.1 j.property.2.1
          (table_near.mp he) x y).trans (mul_le_mul_of_nonneg_right
            (p _ _ i.property.1 j.property.1) ((metric j).nonneg x y))
      obtain ⟨m,met,ok,least⟩ := common_metric z r metric pos bound
      refine ⟨m,met,fun A ha d hd he => ok ⟨(A,d),ha,hd,he⟩,?_,?_⟩
      · exact fun _ x y b hb => least x y b fun i =>
          hb _ i.property.1 _ i.property.2.1 i.property.2.2
      intro bad
      obtain ⟨i⟩ := hj
      exact (bad ⟨i.val.1,i.val.2,i.property⟩).elim
    refine ⟨m₀,hm,fun A ha d hd he => (hj ⟨⟨(A,d),ha,hd,he⟩⟩).elim,?_,fun _ => rfl⟩
    rintro ⟨A,d,ha,hd,he⟩
    exact (hj ⟨⟨(A,d),ha,hd,he⟩⟩).elim

theorem Sharp.sufficient (h : Sharp f F) (hs : ∀ A, S A → 1 ≤ A)
    (hg : ∀ A, S A → 1 ≤ g A) (p : ∀ A B, S A → S B → F (A*B) ≤ g A*g B) :
    Attains f S g := by
  obtain ⟨m,hm⟩ := metric_exists V
  choose D hD using h.estimate hs hg p hm
  exact ⟨D,fun T => (hD T).metric,fun T => (hD T).accuracy⟩

theorem Sharp.simultaneous_iff (h : Sharp f F) (hg : ∀ A, 1 ≤ A → 1 ≤ g A) :
    Simultaneous f g ↔ Feasible F g :=
  ⟨h.necessary (fun _ a => a) hg,h.sufficient (fun _ a => a) hg⟩

end TripleReports
