import TripleReports.Basic
import Mathlib.Tactic.Positivity

/-! A raw report supplies two numbers on every distinct triple. Only these
entries are tested. No consistency assumption on noisy reports is needed. -/
namespace TripleReports

abbrev ArrayOn (V : Type) := V → V → ℝ
abbrev Report (V : Type) := V → V → V → ℝ × ℝ

variable {V : Type} {A B a b c : ℝ} {d e : ArrayOn V}

noncomputable def table (d : ArrayOn V) : Report V := fun x y z =>
  (first (d x y) (d x z) (d y z), middle (d x y) (d x z) (d y z))

def ReportsNear (A : ℝ) (T U : Report V) : Prop :=
  ∀ x y z, x ≠ y → x ≠ z → y ≠ z →
    Near A (T x y z).1 (U x y z).1 ∧ Near A (T x y z).2 (U x y z).2

theorem table_near : ReportsNear A (table d) (table e) ↔ Agree A d e := Iff.rfl

theorem table_pos (hd : IsMetric d) {x y z : V} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    0 < (table d x y z).1 ∧ 0 < (table d x y z).2 := by
  simp only [table,first,middle,lt_min_iff,lt_max_iff]
  exact ⟨⟨hd.pos _ _ xy, hd.pos _ _ xz, hd.pos _ _ yz⟩,Or.inl ⟨hd.pos _ _ xy, hd.pos _ _ xz⟩⟩

theorem Near.symm (h : Near A a b) : Near A b a := And.symm h

theorem Near.trans (h : Near A a b) (t : Near B b c) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    Near (A*B) a c := by
  constructor
  · rw [mul_assoc]
    exact h.1.trans (mul_le_mul_of_nonneg_left t.1 ha)
  · rw [mul_comm A, mul_assoc]
    exact t.2.trans (mul_le_mul_of_nonneg_left h.2 hb)

variable {T U W : Report V}

theorem ReportsNear.symm (h : ReportsNear A T U) : ReportsNear A U T := by
  intro x y z xy xz yz
  obtain ⟨l,r⟩ := h x y z xy xz yz
  exact ⟨l.symm,r.symm⟩

theorem ReportsNear.trans (h : ReportsNear A T U) (t : ReportsNear B U W)
    (ha : 0 ≤ A) (hb : 0 ≤ B) : ReportsNear (A*B) T W := by
  intro x y z xy xz yz
  obtain ⟨p,q⟩ := h x y z xy xz yz
  obtain ⟨r,s⟩ := t x y z xy xz yz
  exact ⟨p.trans r ha hb,q.trans s ha hb⟩

theorem intermediate (ha : 1 ≤ A) (hb : 1 ≤ B) (pa : 0 < a) (pb : 0 < b)
    (h : Near (A*B) a b) :
    Near A a (min (A*a) (B*b)) ∧ Near B b (min (A*a) (B*b)) := by
  have u : a ≤ A*a := le_mul_of_one_le_left pa.le ha
  have v : b ≤ B*b := le_mul_of_one_le_left pb.le hb
  rcases le_total (A*a) (B*b) with l|l
  · rw [min_eq_left l]
    exact ⟨⟨u.trans (le_mul_of_one_le_left (pa.le.trans u) ha),le_rfl⟩,
      ⟨by rw [← mul_assoc,mul_comm B]; exact h.2,l⟩⟩
  rw [min_eq_right l]
  exact ⟨⟨by rw [← mul_assoc]; exact h.1,l⟩,
    ⟨v.trans (le_mul_of_one_le_left (pb.le.trans v) hb),le_rfl⟩⟩

/-- Exact interpolation on each observed coordinate gives a common report. -/
theorem common_report (ha : 1 ≤ A) (hb : 1 ≤ B) (hd : IsMetric d) (he : IsMetric e)
    (h : Agree (A*B) d e) :
    ∃ T, ReportsNear A (table d) T ∧ ReportsNear B (table e) T := by
  let T : Report V := fun x y z =>
    (min (A*(table d x y z).1) (B*(table e x y z).1),
     min (A*(table d x y z).2) (B*(table e x y z).2))
  refine ⟨T,?_⟩
  have aux (x y z : V) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :=
    let p := table_pos hd xy xz yz
    let q := table_pos he xy xz yz
    let a := h x y z xy xz yz
    And.intro (intermediate ha hb p.1 q.1 a.1) (intermediate ha hb p.2 q.2 a.2)
  constructor
  · intro x y z xy xz yz
    have h' := aux x y z xy xz yz
    exact ⟨h'.1.1,h'.2.1⟩
  · intro x y z xy xz yz
    have h' := aux x y z xy xz yz
    exact ⟨h'.1.2,h'.2.2⟩

end TripleReports
