import CompletionSets.NecessityMatching

/-! # Short line configurations with prescribed disjoint pairs -/

namespace CompletionSets.Necessity
noncomputable section
open scoped Classical

variable {X : Type*}

/-- Taking the maximum with the unit discrete metric allows arbitrary
additional points without changing the distances between marked positions. -/
def line (f : X → ℝ) : Table X :=
  fun x y => if x = y then 0 else max 1 |f x - f y|

theorem line_floor (f : X → ℝ) {x y : X} (ne : x ≠ y) : 1 ≤ line f x y := by
  rw [line,ite_eq_right ne]
  exact le_max_left _ _

theorem line_strict (f : X → ℝ) : Strict (line f) := by
  have below (x y : X) : |f x - f y| ≤ line f x y := by
    by_cases eq : x = y
    · simp [line,eq]
    rw [line,ite_eq_right eq]
    exact le_max_right _ _
  have nn (x y) := (abs_nonneg _).trans (below x y)
  refine ⟨⟨nn,fun x => by simp [line],?_,?_⟩,fun ne => zero_lt_one.trans_le (line_floor f ne)⟩
  · intro x y
    unfold line
    rw [eq_comm (a := x),abs_sub_comm]
  intro x y z
  by_cases eq : x = y
  · simp [line,eq]
  rw [line]
  split
  · exact add_nonneg (nn _ _) (nn _ _)
  exact max_le ((line_floor f eq).trans (le_add_of_nonneg_right (nn _ _)))
    ((abs_sub_le _ (f y) _).trans (add_le_add (below x y) (below y z)))

theorem line_eq {f : X → ℝ} {x y : X} {l : ℝ} (hl : 1 ≤ l) (diff : f y = f x + l) :
    line f x y = l := by
  have ne : x ≠ y := by
    intro eq
    rw [eq] at diff
    linarith only [diff,hl]
  rw [line,ite_eq_right ne,abs_sub_comm,diff,add_sub_cancel_left,abs_of_nonneg
    (zero_le_one.trans hl), max_eq_right hl]

theorem line_ceiling {f : X → ℝ} {B : ℝ} (unit : 1 ≤ B)
    (range : ∀ x, 0 ≤ f x ∧ f x ≤ B) (x y : X) : line f x y ≤ B := by
  unfold line
  split
  · exact zero_le_one.trans unit
  exact max_le unit (abs_sub_le_iff.mpr
    ⟨(sub_le_self _ (range y).1).trans (range x).2,
      (sub_le_self _ (range x).1).trans (range y).2⟩)

/-- The middle two positions may coincide, giving the three-point test. -/
structure Order (a b c d : X) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  bd : b ≠ d
  cd : c ≠ d

def marks (a b c d x y : X) : Prop :=
  (x = a ∧ y = d) ∨ (x = d ∧ y = a) ∨ (x = b ∧ y = c) ∨ (x = c ∧ y = b)

def prescribed (a d : X) (u v : ℝ) (x : X) := if x = a ∨ x = d then u else v

variable {a b c d : X} {u v B : ℝ}

theorem Order.matching (h : Order a b c d) : Matching (marks a b c d) := by
  obtain ⟨_,_,_,_,_⟩ := h
  constructor
  · intro x y m
    unfold marks at *
    tauto
  intro x y z m n
  grind [marks]

theorem Order.values (h : Order a b c d)
    (hu : 1 ≤ u) (uh : u ≤ B) (hv : 1 ≤ v) (vh : v ≤ B) :
    Values (marks a b c d) (prescribed a d u v) B := by
  refine ⟨hu.trans uh,fun x => ?_,fun x => ?_,?_⟩
  · unfold prescribed
    split <;> assumption
  · unfold prescribed
    split <;> assumption
  intro x y m
  rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp [prescribed,h.ab.symm,h.ac.symm,h.bd,h.cd]

/-- Place a,b,c,d at coordinates 0,1,1+s,2+s. -/
theorem Order.witness (h : Order a b c d) {s : ℝ} (nn : 0 ≤ s) (ceiling : 2+s ≤ B)
    (hv : 1 ≤ v) (same : b = c → s = 0) (diff : b ≠ c → s = v) :
    ∃ q, Fits (box (marks a b c d) (prescribed a d (2+s) v) 1)
      (box (marks a b c d) (prescribed a d (2+s) v) B) q ∧ q a b = 1 ∧ q c d = 1 := by
  let f (x : X) := if x = a then (0:ℝ) else if x = d then 2+s else if x = c then 1+s else 1
  have fa : f a = 0 := by simp [f]
  have fd : f d = 2+s := by simp [f,h.ad.symm]
  have fc : f c = 1+s := by simp [f,h.ac.symm,h.cd]
  have fb : f b = 1 := by
    by_cases bc : b = c
    · rw [bc,fc,same bc,add_zero]
    simp [f,h.ab.symm,h.bd,bc]
  have hr (x) : 0 ≤ f x ∧ f x ≤ B := by
    unfold f
    split_ifs <;> constructor <;> linarith only [nn,ceiling]
  have wide : 1 ≤ 2+s := by linarith only [nn]
  have ad : line f a d = 2+s := line_eq wide (by rw [fd,fa,zero_add])
  have bc (ne : b ≠ c) : line f b c = v := line_eq hv (by rw [fb,fc,diff ne])
  have fix (x y) (ne : x ≠ y) (m : marks a b c d x y) :
      line f x y = prescribed a d (2+s) v x := by
    rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simpa [prescribed] using ad
    · rw [(line_strict f).symm]
      simpa [prescribed] using ad
    · simpa [prescribed,h.ab.symm,h.bd] using bc ne
    · rw [(line_strict f).symm]
      simpa [prescribed,h.ac.symm,h.cd] using bc (Ne.symm ne)
  exact ⟨line f, fits_box (line_strict f) (fun _ _ => line_floor f)
    (line_ceiling (wide.trans ceiling) hr) fix, line_eq le_rfl (by rw [fa,fb,zero_add]),
    line_eq le_rfl (by rw [fc,fd]; linarith)⟩

theorem Order.close (h : Order a b c d) {w : Table X}
    (nn : ∀ x y, 0 ≤ w x y) (sym : ∀ x y, w x y = w y x) (u k : ℝ) :
    Within w (box (marks a b c d) (prescribed a d u (1+w b c)) k)
      (box (marks a b c d) (prescribed a d (u+w a d) 1) k) := by
  apply box_within nn
  intro x y _ m
  rcases m with ⟨l,t⟩|⟨l,t⟩|⟨l,t⟩|⟨l,t⟩ <;> subst x y
  · simp only [prescribed,true_or,ite_true]
    constructor <;> linarith only [nn a d]
  · rw [sym d a]
    simp only [prescribed,or_true,ite_true]
    constructor <;> linarith only [nn a d]
  · simp only [prescribed,h.ab.symm,h.bd,or_false,ite_false]
    constructor <;> linarith only [nn b c]
  rw [sym c b]
  simp only [prescribed,h.ac.symm,h.cd,or_false,ite_false]
  constructor <;> linarith only [nn b c]

end
end CompletionSets.Necessity
